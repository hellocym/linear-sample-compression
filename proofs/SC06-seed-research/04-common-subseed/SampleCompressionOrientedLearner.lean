import SampleCompressionCommonSubseed
import Mathlib.Tactic.Linarith

/-! A generic obstruction to sparsifying an arbitrary fixed weak learner.
A bipartite oriented error graph gives an honest one-example weak learner
on every weighted constant-label sample; a two-point witness can obstruct
a small subset of its possible outputs. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u} [Fintype X]

def OrientedErrors (side : X → Bool) (e : X → X → Bool) : Prop :=
  (∀ x y, e x y = true → side x ≠ side y) ∧
  (∀ x y, e x y = true → e y x = false)

noncomputable def errMass (e : X → X → Bool) (w : X → ℕ) (x : X) : ℕ :=
  by classical exact ∑ y, if e x y then w y else 0

/-- Weighted averaging over the selected training point itself proves the
weak guarantee. No VC theorem or sampling guarantee is used. -/
theorem oriented_weighted_weak {side : X → Bool} {e : X → X → Bool}
    (he : OrientedErrors side e) (w : X → ℕ) (hw : 0 < ∑ x, w x) :
    ∃ x, 0 < w x ∧ 4*errMass e w x ≤ ∑ y, w y := by
  classical
  let M := ∑ x, w x
  let a := ∑ x, if side x then w x else 0
  let b := ∑ x, if side x then 0 else w x
  let F := ∑ x, w x * errMass e w x
  have hM : a+b=M := by
    dsimp [a,b,M]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases side x <;> simp
  have hpair (x y : X) :
      w x*(if e x y then w y else 0)+w y*(if e y x then w x else 0) ≤
      (if side x then w x else 0)*(if side y then 0 else w y) +
      (if side y then w y else 0)*(if side x then 0 else w x) := by
    by_cases hxy : e x y = true
    · have hne := he.1 x y hxy
      have hyx := he.2 x y hxy
      cases hx : side x <;> cases hy : side y <;> simp_all [Nat.mul_comm]
    · have hx0 : e x y = false := by cases hh : e x y <;> simp_all
      by_cases hyx : e y x = true
      · have hne := he.1 y x hyx
        cases hx : side x <;> cases hy : side y <;> simp_all [Nat.mul_comm]
      · have hy0 : e y x = false := by cases hh : e y x <;> simp_all
        simp [hx0,hy0]
  have hswap :
      (∑ x, ∑ y, w y*(if e y x then w x else 0)) =
      ∑ x, ∑ y, w x*(if e x y then w y else 0) :=
    Finset.sum_comm
  have hFexp : F = ∑ x, ∑ y, w x*(if e x y then w y else 0) := by
    simp only [F,errMass,Finset.mul_sum]
  have hfirst :
      (∑ x, ∑ y, (if side x then w x else 0)*(if side y then 0 else w y)) = a*b := by
    dsimp [a,b]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hsecond :
      (∑ x, ∑ y, (if side y then w y else 0)*(if side x then 0 else w x)) = a*b := by
    rw [Finset.sum_comm]
    exact hfirst
  have hAB : 2*F ≤ 2*(a*b) := by
    calc
      2*F = F+F := by omega
      _ = (∑ x, ∑ y, w x*(if e x y then w y else 0)) +
          (∑ x, ∑ y, w y*(if e y x then w x else 0)) := by rw [hFexp,hswap]
      _ = ∑ x, ∑ y, (w x*(if e x y then w y else 0)+w y*(if e y x then w x else 0)) := by
        simp only [Finset.sum_add_distrib]
      _ ≤ ∑ x, ∑ y, ((if side x then w x else 0)*(if side y then 0 else w y) +
          (if side y then w y else 0)*(if side x then 0 else w x)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpair x y
      _ = _ := by simp only [Finset.sum_add_distrib,hfirst,hsecond,two_mul]
  have hF : F ≤ a*b := by omega
  have hbnd : 4*F ≤ M*M := by
    have hsq : 0 ≤ ( (a : ℤ) - (b : ℤ))^2 := sq_nonneg _
    have h : 4*a*b ≤ (a+b)*(a+b) := by
      exact_mod_cast (show 4*(a : ℤ)*(b : ℤ) ≤ ((a : ℤ)+b)*((a : ℤ)+b) by nlinarith)
    rw [hM] at h
    exact (Nat.mul_le_mul_left 4 hF).trans (by simpa [Nat.mul_assoc] using h)
  by_contra hn
  push Not at hn
  have hpoint (x : X) : (M+1)*w x ≤ 4*(w x*errMass e w x) := by
    by_cases h : 0 < w x
    · have hx : M+1 ≤ 4*errMass e w x := by
        dsimp [M]
        exact Nat.succ_le_of_lt (hn x h)
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (w x) hx
    · have hz : w x=0 := by omega
      simp [hz]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => hpoint x)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  change (M+1)*M ≤ 4*F at hsum
  have hpos : 0 < M := hw
  rw [Nat.add_mul,Nat.one_mul] at hsum
  omega

omit [Fintype X] in
/-- If two sample points jointly reject every candidate, no 3/4 law exists. -/
theorem no_weakLaw_of_two_errors {C : Finset (X → Bool)} {S : Sample X}
    {p q : X × Bool} (hp : p ∈ S) (hq : q ∈ S)
    (herr : ∀ g ∈ C, g p.1 ≠ p.2 ∨ g q.1 ≠ q.2) : ¬ WeakLaw C S := by
  classical
  rintro ⟨w,hw,h⟩
  have hsum :
      (∑ g ∈ C.filter (fun g => g p.1=p.2), w g) +
      (∑ g ∈ C.filter (fun g => g q.1=q.2), w g) ≤ ∑ g ∈ C, w g := by
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro g hg
    rcases herr g hg with he | he
    · by_cases hq' : g q.1=q.2 <;> simp [he,hq']
    · by_cases hp' : g p.1=p.2 <;> simp [he,hp']
  have h1 := h p hp
  have h2 := h q hq
  omega

omit [Fintype X] in
theorem no_weakOn_of_two_errors {C : Finset (X → Bool)} {S : Sample X}
    {p q : X × Bool} (hp : p ∈ S) (hq : q ∈ S)
    (herr : ∀ g ∈ C, g p.1 ≠ p.2 ∨ g q.1 ≠ q.2) : ¬ WeakOn C S := by
  classical
  intro hw
  by_cases hpeq : p=q
  · subst q
    obtain ⟨g,hg,hc⟩ := hw {p} (Finset.singleton_subset_iff.mpr hp)
    have he : g p.1 ≠ p.2 := (herr g hg).elim id id
    have hz : correctPoints g {p} = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hxp,hfit⟩ := Finset.mem_filter.mp hx
      have heq := Finset.mem_singleton.mp hxp
      subst x
      exact he hfit
    rw [hz] at hc
    simp at hc
  · obtain ⟨g,hg,hc⟩ := hw {p,q} (Finset.insert_subset_iff.mpr
      ⟨hp,Finset.singleton_subset_iff.mpr hq⟩)
    have he : (correctPoints g {p,q}).card ≤ 1 := by
      rcases herr g hg with h | h
      · have hsub : correctPoints g {p,q} ⊆ {q} := by
          intro x hx
          obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (h he).elim
          · exact hx
        simpa using Finset.card_le_card hsub
      · have hsub : correctPoints g {p,q} ⊆ {p} := by
          intro x hx
          obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_singleton_self _
          · have hxq := Finset.mem_singleton.mp hx
            subst x
            exact (h he).elim
        simpa using Finset.card_le_card hsub
    have hn : ({p,q} : Sample X).card=2 := by simp [hpeq]
    rw [hn] at hc
    omega

/-- Abstract extension property: any at most k training points on one side
have a common outgoing error on the other side. -/
def CommonError (side : X → Bool) (e : X → X → Bool) (k : ℕ) : Prop :=
  ∀ (T : Finset X), T.card ≤ k → ∀ b : Bool, (∀ x ∈ T, side x = b) →
    ∃ y, ∀ x ∈ T, e x y = true

noncomputable def orientedPool (e : X → X → Bool) (T : Finset X) :
    Finset (X → Bool) := by
  classical
  exact insert (fun _ : X => false) (T.image (fun x y => !(e x y)))

noncomputable def allTrueSample (X : Type u) [Fintype X] : Sample X :=
  by classical exact Finset.univ.image (fun x : X => (x,true))

theorem no_small_oriented_pool_weakOn {side : X → Bool} {e : X → X → Bool} {k : ℕ}
    (hc : CommonError side e k) (T : Finset X) (hT : T.card ≤ k) :
    ¬ WeakOn (orientedPool e T) (allTrueSample X) := by
  classical
  let L := T.filter (fun x => side x = false)
  let R := T.filter (fun x => side x = true)
  obtain ⟨p,hp⟩ := hc L ((Finset.card_filter_le _ _).trans hT) false
    (fun x hx => (Finset.mem_filter.mp hx).2)
  obtain ⟨q,hq⟩ := hc R ((Finset.card_filter_le _ _).trans hT) true
    (fun x hx => (Finset.mem_filter.mp hx).2)
  apply no_weakOn_of_two_errors (p := (p,true)) (q := (q,true))
  · exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩
  intro g hg
  change g ∈ insert (fun _ : X => false) (T.image (fun x y => !(e x y))) at hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · exact Or.inl Bool.false_ne_true
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
  cases hside : side x
  · exact Or.inl (by simp [hp x (Finset.mem_filter.mpr ⟨hx,hside⟩)])
  · exact Or.inr (by simp [hq x (Finset.mem_filter.mpr ⟨hx,hside⟩)])

theorem no_small_oriented_pool {side : X → Bool} {e : X → X → Bool} {k : ℕ}
    (hc : CommonError side e k) (T : Finset X) (hT : T.card ≤ k) :
    ¬ WeakLaw (orientedPool e T) (allTrueSample X) :=
  fun h => no_small_oriented_pool_weakOn hc T hT (weakOn_of_law h)

#print axioms no_weakOn_of_two_errors
#print axioms oriented_weighted_weak
#print axioms no_weakLaw_of_two_errors
#print axioms no_small_oriented_pool
end SampleCompression.SeedResearch
