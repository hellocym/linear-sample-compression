import SampleCompressionRateSubsample

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Elementary estimates for the confidence guarantee. -/
variable {D k m : ℕ}

lemma scale_seven (hd : 2 ≤ D) (hk : 0 < k) (hm : m ≤ (D^2*16)*k) :
    ((m/k:ℕ):ℝ) + 2 ≤ (D:ℝ)^7 := by
  have hu : m/k ≤ D^2*16 := by
    apply Nat.le_of_mul_le_mul_right _ hk
    exact (Nat.div_mul_le_self _ _).trans hm
  have hh : 32 ≤ D^5 := Nat.pow_le_pow_left hd 5
  have h2 : 4 ≤ D^2 := Nat.pow_le_pow_left hd 2
  have h : m/k + 2 ≤ D^7 := by
    rw [show 7 = 2+5 from rfl,pow_add]
    nlinarith [Nat.mul_le_mul_left (D^2) hh]
  exact_mod_cast h

lemma decay_unit (hd : 2 ≤ D) :
    2*(D:ℝ)^7 * (1 - (D:ℝ)⁻¹ + (2*D:ℝ)⁻¹)^(D^2*16) ≤ (2*D:ℝ)⁻¹ := by
  have h : (2:ℝ) ≤ D := by exact_mod_cast hd
  have pd : 0 < (D:ℝ) := by linarith
  let t := (2*D:ℝ)⁻¹
  have pt : 0 < t := by unfold t; positivity
  have lt : t ≤ 1 := (inv_le_one₀ (by positivity : (0:ℝ) < 2*D)).mpr (by linarith)
  have aux (i : ℕ) : 1+(i:ℝ)*t ≤ (1+t)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right ih pt.le,show 0 ≤ (i:ℝ)*t^2 by positivity]
  have hh : 1+(D:ℝ)/2 ≤ (1+t)^(D^2) := by
    apply le_trans _ (aux (D^2))
    unfold t
    push_cast
    field_simp
    linarith
  have hu : 2*(D:ℝ) ≤ ((1+t)^(D^2))^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hh 2)
    nlinarith [sq_nonneg ((D:ℝ)-2)]
  have big : (2*(D:ℝ)^7)*(2*D:ℝ) ≤ (1+t)^(D^2*16) := by
    rw [pow_mul,show 16 = 2*8 from rfl,pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hu 8)
    nlinarith [show 0 ≤ (D:ℝ)^8 by positivity]
  rw [show 1-(D:ℝ)⁻¹+(2*D:ℝ)⁻¹ = 1-t by unfold t; field_simp; ring,
    ← one_div,le_div_iff₀ (by positivity)]
  rw [mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right big (pow_nonneg (sub_nonneg.mpr lt) _))
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr lt)) (by nlinarith)

#print axioms decay_unit

end
end SampleCompression.SeedResearch.Rate
