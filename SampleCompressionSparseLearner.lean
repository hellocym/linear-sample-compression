import SampleCompressionProperSubseed
import SampleCompressionGreedyWeakTrace

/-! A sharper, tight common-seed bound for sparse-error proper learners.
Only the first three error sets need to be recorded, not the fourth. -/
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving
universe u
variable {X : Type u}

theorem proper_subseed_bounded_errors {H : Set (X → Bool)} {S K0 : Sample X}
    (A : Sample X → X → Bool) (hK0 : K0 ⊆ S)
    (hA : ∀ K ⊆ S, A K ∈ H ∧ Fits (A K) K)
    {r : ℕ} (hbound : ∀ g ∈ H, Fits g K0 → (deviations g S).card ≤ r) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ K0.card+3*r ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  let seed : ℕ → Sample X := Nat.rec K0 (fun _ U => U ∪ deviations (A U) S)
  have hsuc (n : ℕ) : seed (n+1) = seed n ∪ deviations (A (seed n)) S := rfl
  have hm : Monotone seed := monotone_nat_of_le_succ fun n => by
    rw [hsuc]
    exact Finset.subset_union_left
  have hsub (n : ℕ) : seed n ⊆ S := by
    induction n with
    | zero => exact hK0
    | succ n ih => rw [hsuc]; exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hcard (n : ℕ) : (seed n).card ≤ K0.card+n*r := by
    induction n with
    | zero => change K0.card ≤ _; simp
    | succ n ih =>
      obtain ⟨hg,hfit⟩ := hA (seed n) (hsub n)
      have hf0 : Fits (A (seed n)) K0 := fun x y hp => hfit x y (hm (Nat.zero_le n) hp)
      have hb := hbound _ hg hf0
      rw [hsuc]
      exact (Finset.card_union_le _ _).trans (by rw [Nat.succ_mul]; omega)
  let K := seed 3
  let f (i : Fin 4) := A (seed i.val)
  let D (i : Fin 4) := deviations (f i) S
  have hf (i : Fin 4) : f i ∈ subseedPool (fun T => {A T}) K := by
    exact mem_subseedPool_iff.mpr ⟨seed i.val,hm (by omega : i.val≤3),Finset.mem_singleton_self _⟩
  have hpair {i j : Fin 4} {p : X × Bool} (hi : p ∈ D i) (hj : p ∈ D j) : i=j := by
    have help (a b : Fin 4) (hab : a.val<b.val) (ha : p ∈ D a) (hb : p ∈ D b) : False := by
      have h1 : D a ⊆ seed (a.val+1) := by rw [hsuc]; exact Finset.subset_union_right
      have h2 := hm (by omega : a.val+1≤b.val)
      have hp := (h1.trans h2) ha
      have hh := (hA (seed b.val) (hsub b.val)).2 p.1 p.2 hp
      exact (Finset.mem_filter.mp hb).2 hh.symm
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (help i j h hi hj).elim
    · exact Fin.ext h
    · exact (help j i h hj hi).elim
  refine ⟨K,hsub 3,hcard 3,?_⟩
  by_cases hE : ∃ i, D i=∅
  · obtain ⟨i,hi⟩ := hE
    apply weakLaw_of_fitting_row (hf i)
    intro x y hp
    by_contra hn
    have hmem : (x,y) ∈ D i := Finset.mem_filter.mpr ⟨hp,Ne.symm hn⟩
    rw [hi] at hmem
    exact Finset.notMem_empty _ hmem
  · have hfinj : Function.Injective f := by
      intro i j he
      obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hE ⟨i,h⟩)
      have hj : p ∈ D j := by
        have e : D i = D j := congrArg (fun g => deviations g S) he
        exact e ▸ hp
      exact hpair hp hj
    let C := Finset.univ.image f
    have hCc : C.card=4 := by rw [Finset.card_image_of_injective _ hfinj,Finset.card_univ,Fintype.card_fin]
    have hCP : C ⊆ subseedPool (fun T => {A T}) K := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact hf i
    refine weakLaw_of_subpool hCP (Finset.card_pos.mp (by omega)) ?_
    intro p hp
    have hbad : (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro g hg j hj
      obtain ⟨hgC,hgn⟩ := Finset.mem_filter.mp hg
      obtain ⟨hjC,hjn⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hjC
      exact congrArg f (hpair (Finset.mem_filter.mpr ⟨hp,Ne.symm hgn⟩)
        (Finset.mem_filter.mpr ⟨hp,Ne.symm hjn⟩))
    have hsum : (C.filter (fun g => g p.1=p.2)).card +
        (C.filter (fun g => g p.1≠p.2)).card=C.card :=
      Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1=p.2)
    omega

/-- Every subclass of the small-support class, even if not downward closed,
admits a common seed of 3d for any proper consistent learner. -/
theorem proper_subseed_smallSupport {H : Set (X → Bool)} {S : Sample X}
    {d : ℕ} (hH : H ⊆ SmallSupport X d) (hs : Realizable H S)
    (A : Sample X → X → Bool) (hA : ∀ K ⊆ S, A K ∈ H ∧ Fits (A K) K) :
    ∃ K : Sample X, K ⊆ S ∧ K.card≤3*d ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hs
  let P := positives S
  have hP : P ⊆ S := Finset.filter_subset _ _
  have hPc : P.card≤d := support_positive_card (hH ht) htfit
  have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    have hh := htfit p.1 p.2 hp
    have hh' := htfit q.1 q.2 hq
    exact hh.symm.trans (he.symm ▸ hh')
  have hB : ∀ g ∈ H, Fits g P → (deviations g S).card≤d-P.card := by
    intro g hg hfit
    let E := deviations g S
    have hE : E ⊆ S := Finset.filter_subset _ _
    have hdisj : Disjoint P E := by
      apply Finset.disjoint_left.mpr
      intro p hp he
      exact (Finset.mem_filter.mp he).2 (hfit p.1 p.2 hp).symm
    have hgtrue : ∀ x ∈ (P ∪ E).image Prod.fst, g x=true := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (hfit p.1 p.2 hp).trans (Finset.mem_filter.mp hp).2
      · have hbad := (Finset.mem_filter.mp hp).2
        cases hb : p.2
        · cases hg' : g p.1 <;> simp_all
        · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hE hp,hb⟩
          exact (hbad (hfit p.1 p.2 hpP).symm).elim
    have hc := hH hg ((P ∪ E).image Prod.fst) hgtrue
    rw [Finset.card_image_of_injOn (hinj.mono (Finset.union_subset hP hE)),
      Finset.card_union_of_disjoint hdisj] at hc
    change E.card≤d-P.card
    omega
  obtain ⟨K,hKS,hKc,hlaw⟩ := proper_subseed_bounded_errors A hP hA hB
  exact ⟨K,hKS,hKc.trans (by omega),hlaw⟩

#print axioms proper_subseed_bounded_errors
#print axioms proper_subseed_smallSupport
end SampleCompression.SeedResearch
