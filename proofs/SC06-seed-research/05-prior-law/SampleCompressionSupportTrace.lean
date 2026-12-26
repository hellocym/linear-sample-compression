import SampleCompressionSupportCollision

/-! Collision probability controls the number of distinct labelings.
Weighted counting turns the bound into a shattered subset. -/
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X Y I : Type} {S U : Finset X} {G : Set (X → Bool)} {d : ℕ}

noncomputable def label (S : Finset X) (g : X → Bool) := S.filter fun x => g x = true

noncomputable def patterns (S : Finset X) (G : Set (X → Bool)) :=
  S.powerset.filter fun U => ∃ g ∈ G, label S g = U

lemma mem_patterns {g : X → Bool} (S : Finset X) (hg : g ∈ G) :
    label S g ∈ patterns S G :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),g,hg,rfl⟩

lemma sub_patterns (hu : U ∈ patterns S G) : U ⊆ S :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1

lemma shatter_patterns (hu : U ∈ (patterns S G).shatterer) :
    U ⊆ S ∧ Shatters G U := by
  have h := Finset.mem_shatterer.mp hu
  obtain ⟨V,hv,hs⟩ := h.exists_superset
  have sub := hs.trans (sub_patterns hv)
  refine ⟨sub,fun b => ?_⟩
  obtain ⟨W,hw,he⟩ := h (Finset.filter_subset (fun x => b x = true) U)
  obtain ⟨g,hg,rfl⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨g,hg,fun x hx => Bool.eq_iff_iff.mpr ?_⟩
  simpa only [Finset.mem_inter,label,Finset.mem_filter,hx,sub hx,true_and] using
    Finset.ext_iff.mp he x

lemma label_eq {g k : X → Bool} : label S g = label S k ↔ ∀ x ∈ S, g x = k x := by
  constructor
  · intro he x hx
    apply Bool.eq_iff_iff.mpr
    simpa only [label,Finset.mem_filter,hx,true_and] using Finset.ext_iff.mp he x
  intro he
  ext x
  by_cases hx : x ∈ S
  · simp [label,hx,he x hx]
  simp [label,hx]

lemma collision_bound [Fintype Y] [Nonempty Y] (S : Finset X) (h : Y → X → Bool) :
    1 ≤ ((patterns S (Set.range h)).card:ℚ) * collision S h := by
  let F := patterns S (Set.range h)
  let L (v) := label S (h v)
  let a (v) (U) := bit (L v = U)
  let p (U) := avg (fun v => a v U)
  have mem (v) : L v ∈ F := mem_patterns _ (Set.mem_range_self v)
  have one : ∑ U ∈ F, p U = 1 := by
    unfold p
    rw [← avg_sum,← avg_const (A := Y) 1]
    apply avg_congr
    intro v
    rw [Finset.sum_eq_single_of_mem (L v) (mem v)]
    · simp [a]
    exact fun _ _ hn => ite_eq_right (Ne.symm hn)
  have sq : ∑ U ∈ F, p U ^ 2 = collision S h := by
    have he (U) : p U ^ 2 = avg (fun v => avg fun w => a v U * a w U) := by
      simp_rw [avg_mul]
      change p U ^ 2 = avg (fun v => a v U * p U)
      simp_rw [mul_comm _ (p U),avg_mul]
      exact pow_two _
    simp_rw [he]
    rw [← avg_sum]
    apply avg_congr
    intro v
    rw [← avg_sum]
    apply avg_congr
    intro w
    rw [Finset.sum_eq_single_of_mem (L v) (mem v)]
    · simp only [a,L,eq_self,bit_true,one_mul,← label_eq,eq_comm]
    intro U _ hn
    rw [show a v U = 0 from ite_eq_right (Ne.symm hn),zero_mul]
  have he := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℚ)) p
  simpa only [one_mul,one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq] using he

#print axioms collision_bound

lemma weighted64_sum (T : Finset X) :
    ∑ K ∈ T.powerset, 64^(T.card-K.card) = 65^T.card := by
  have h := Finset.prod_add (fun _ : X => (1:ℕ)) (fun _ => 64) T
  simp only [show (1:ℕ)+64=65 by decide,Finset.prod_const,one_pow,one_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hK)]

lemma weighted64 (T : Finset X) (A : Finset (Finset X))
    (hsub : ∀ S ∈ A, S ⊆ T) {d : ℕ} (hd : ∀ S ∈ A.shatterer, S.card ≤ d) :
    A.card * 64^T.card ≤ 65^T.card * 64^d := by
  have sub : A.shatterer ⊆ T.powerset := by
    intro S hs
    obtain ⟨U,hu,h⟩ := (Finset.mem_shatterer.mp hs).exists_superset
    exact Finset.mem_powerset.mpr (h.trans (hsub U hu))
  calc
    _ ≤ A.shatterer.card * 64^T.card := Nat.mul_le_mul_right _ A.card_le_card_shatterer
    _ = ∑ _S ∈ A.shatterer, 64^T.card := by simp
    _ ≤ ∑ S ∈ A.shatterer, 64^(T.card-S.card) * 64^d := by
      apply Finset.sum_le_sum
      intro S hs
      rw [← pow_add]
      have := hd S hs
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ S ∈ T.powerset, 64^(T.card-S.card) * 64^d :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = _ := by rw [← Finset.sum_mul,weighted64_sum]

lemma count_cost {n M d : ℕ} (h : 1 ≤ (M:ℚ)*(59/64:ℚ)^n)
    (hm : M * 64^n ≤ 65^n * 64^d) : n ≤ 64*d := by
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h
  have left : 64^n ≤ M*59^n := by exact_mod_cast h
  have h0 : 4096^n ≤ 3835^n * 64^d := by
    calc
      _ = 64^n * 64^n := by rw [← mul_pow]; rfl
      _ ≤ M*59^n * 64^n := Nat.mul_le_mul_right _ left
      _ = M*64^n * 59^n := by ring
      _ ≤ 65^n * 64^d * 59^n := Nat.mul_le_mul_right _ hm
      _ = _ := by rw [mul_right_comm,← mul_pow]; rfl
  by_contra! hn
  have bad : (4096^64)^n ≤ (3835^64*64)^n := by
    calc
      _ = (4096^n)^64 := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ (3835^n * 64^d)^64 := Nat.pow_le_pow_left h0 _
      _ = (3835^64)^n * 64^(64*d) := by
        rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm n 64,mul_comm d 64]
      _ ≤ (3835^64)^n * 64^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn.le)
      _ = _ := by rw [mul_pow]
  exact (Nat.pow_lt_pow_left (by decide : 3835^64*64 < 4096^64) (by omega : n ≠ 0)).not_ge bad

theorem collision_vc [Fintype Y] [Nonempty Y] {h : Y → X → Bool}
    (hd : VCAtMost (Set.range h) d) (hl : collision S h ≤ (59/64:ℚ)^S.card) :
    S.card ≤ 64*d := by
  exact count_cost ((collision_bound S h).trans (mul_le_mul_of_nonneg_left hl (by positivity)))
    (weighted64 S _ (fun _ hu => sub_patterns hu) (fun U hu => hd U (shatter_patterns hu).2))

variable [Fintype I] {E : X → Finset I}

def UniformVC (E : X → Finset I) (d : ℕ) : Prop :=
  ∀ G : I → Set (X → Bool), (∀ i, VCAtMost (G i) 1) →
    ∀ f : Table X I, VCAtMost (Model E f G) d

theorem finite_lower [Fintype X] (hd : UniformVC E d) : Bound E (64*d) := by
  intro S hs
  let q := 4*(S.card+2)
  let _ : NeZero q := ⟨by unfold q; omega⟩
  obtain ⟨p,f,hc⟩ := collision_witness (q := q) hs le_rfl
  apply collision_vc _ hc
  intro T ht
  apply hd (fun i => Set.range (cut (p i))) (fun i => cut_vc (p i)) f T
  intro b
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := ht b
  exact ⟨_,⟨fun i => cut (p i) (v i),fun i => Set.mem_range_self _,rfl⟩,hv⟩

#print axioms collision_vc
#print axioms finite_lower

end SampleCompression.SeedResearch.Support
