import SampleCompressionSupportRank

/-! A normalized support price bounds the residual candidate lists. -/
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {I X : Type} [Fintype I] {E : X → Finset I} {w : I → ℚ} {d r : ℕ}

structure Cheap (E : X → Finset I) (w : I → ℚ) (d : ℕ) : Prop where
  one : ∀ i, 1 ≤ w i
  prod : (∏ i, w i) ≤ 4^d
  low : ∀ x, cost w (E x) < 1/2

lemma Cheap.large (h : Cheap E w d) {x : X} {i : I} (hi : i ∈ E x) : 2 ≤ w i := by
  have hn (j) : 0 ≤ (w j)⁻¹ := inv_nonneg.mpr (by linarith [h.one j])
  have hh : (w i)⁻¹ < 1/2 :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => hn j) hi) (h.low x)
  rw [← one_div,div_lt_div_iff₀ (by linarith [h.one i]) (by norm_num)] at hh
  linarith

lemma Cheap.subprod (h : Cheap E w d) (U : Finset I) :
    ∏ i ∈ U, w i ≤ (2 : ℚ)^(2*d) := by
  have eq : (∏ i ∈ U, w i) = ∏ i, if i ∈ U then w i else 1 := by
    rw [Finset.prod_ite_mem,Finset.univ_inter]
  rw [eq,pow_mul]
  apply le_trans _ h.prod
  apply prod_mono
  · intro i _
    split <;> linarith [h.one i]
  intro i _
  split
  · exact le_rfl
  exact h.one _

lemma Cheap.active (h : Cheap E w d) (K : Finset X) : (K.biUnion E).card ≤ 2*d := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp
  apply le_trans _ (h.subprod (K.biUnion E))
  rw [← Finset.prod_const]
  apply prod_mono (fun _ _ => by norm_num)
  intro i hi
  obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
  exact h.large hx

lemma Cheap.bits (h : Cheap E w d) (K : Finset X) :
    ∑ i ∈ K.biUnion E, width ⌊w i⌋₊ ≤ 4*d := by
  let U := K.biUnion E
  have le : ∑ i ∈ U, Nat.log 2 ⌊w i⌋₊ ≤ 2*d := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp
    apply le_trans _ (h.subprod U)
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_mono (fun _ _ => by positivity)
    intro i _
    have hn : 1 ≤ ⌊w i⌋₊ := Nat.le_floor (by simpa using h.one i)
    have hpow : (2:ℚ)^Nat.log 2 ⌊w i⌋₊ ≤ (⌊w i⌋₊:ℚ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show ⌊w i⌋₊ ≠ 0 by omega)
    exact hpow.trans (Nat.floor_le (by linarith [h.one i]))
  unfold width
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  unfold U at le
  have := h.active K
  omega

lemma Cheap.total (h : Cheap E w d) (K : Finset X) :
    (∑ i ∈ K.biUnion E, 2*((degree E K i : ℚ)/(⌊w i⌋₊:ℚ)^2)) ≤ (K.card:ℚ) := by
  let U := K.biUnion E
  have swap : ∑ i ∈ U, (degree E K i : ℚ) * (w i)⁻¹ = ∑ x ∈ K, cost w (E x) := by
    have one (i) : (degree E K i : ℚ) * (w i)⁻¹ =
        ∑ x ∈ K, if i ∈ E x then (w i)⁻¹ else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl
    simp_rw [one]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    have sub : E x ⊆ U := fun i hi => Finset.mem_biUnion.mpr ⟨x,hx,hi⟩
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr sub,cost]
  rw [← Finset.mul_sum]
  calc
    _ ≤ 2 * ∑ i ∈ U, (degree E K i : ℚ) * (w i)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
      have hf : 2 ≤ ⌊w i⌋₊ := Nat.le_floor (by simpa using h.large hx)
      have hh : (2:ℚ) ≤ ⌊w i⌋₊ := by exact_mod_cast hf
      have he : w i ≤ (⌊w i⌋₊:ℚ)^2 := by nlinarith [Nat.lt_floor_add_one (w i)]
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith [h.one i]) he
    _ ≤ _ := by
      rw [swap]
      have hh := Finset.sum_le_sum (s := K) (fun x _ => (h.low x).le)
      rw [Finset.sum_const,nsmul_eq_mul] at hh
      linarith

theorem Cheap.pay (h : Cheap E w d) {K : Finset X} (hk : K.card ≤ r*(2*d))
    (hr : 0 < r) (A : I → ℕ) (ha : Affordable E K r A) :
    ∑ i ∈ K.biUnion E, Nat.clog 2 (A i) ≤ 14*(r*d) := by
  let U := K.biUnion E
  have hh := Finset.sum_le_sum (s := U) (fun i _ => ha i ⌊w i⌋₊
    (show 0 < ⌊w i⌋₊ from Nat.le_floor (by simpa using h.one i)))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  have h1 : ∑ i ∈ U, (width ⌊w i⌋₊ : ℚ) ≤ 4*d := by exact_mod_cast h.bits K
  have h2 : (U.card:ℚ) ≤ 2*d := by exact_mod_cast h.active K
  have h3 : (K.card:ℚ) ≤ (r:ℚ)*(2*d) := by exact_mod_cast hk
  have h4 : (1:ℚ) ≤ r := by exact_mod_cast hr
  have h5 : ∑ i ∈ U, (Nat.clog 2 (A i) : ℚ) ≤ 14*((r:ℚ)*d) := by
    have ht := h.total K
    change (∑ i ∈ U, _) ≤ _ at ht
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℚ) r),
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℚ) r),
      mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℚ) d)]
  exact_mod_cast h5

#print axioms Cheap.pay

end SampleCompression.SeedResearch.Support
