import SampleCompressionRateAdd

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! The number of observations needed to reduce the total discounted
mass of inaccurate outputs, without a logarithm in the class size. -/
variable {N L r : ℕ} {w : ℝ}

def cutoff (N L r : ℕ) := N*L*(r+1)

lemma decay_half (hn : 0 < N) :
    (1-(N:ℝ)⁻¹)^N ≤ 1/2 := by
  have pn : (0:ℝ) < N := by positivity
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  have low : (2:ℝ) ≤ (1+(N:ℝ)⁻¹)^N := by
    apply le_trans _ (one_add_mul_le_pow (show -2 ≤ (N:ℝ)⁻¹ from le_trans (by norm_num) (by positivity : 0 ≤ (N:ℝ)⁻¹)) N)
    rw [mul_inv_cancel₀ pn.ne']; norm_num
  have l : 0 ≤ 1-(N:ℝ)⁻¹ := sub_nonneg.mpr ((inv_le_one₀ pn).mpr h)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans (mul_le_mul_of_nonneg_left low (pow_nonneg l _))
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg l (by positivity)) (by nlinarith [sq_nonneg ((N:ℝ)⁻¹)])

theorem decay_cut (hd : 0 < N) (hl : N ≤ 2^L) (r : ℕ) :
    (1-(N:ℝ)⁻¹)^cutoff N L r ≤ ((N:ℝ)⁻¹)^(r+1) := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hd
  have pos : 0 ≤ 1-(N:ℝ)⁻¹ := sub_nonneg.mpr
    ((inv_le_one₀ (by positivity : (0:ℝ) < N)).mpr h)
  rw [cutoff,pow_mul,pow_mul (1-(N:ℝ)⁻¹)]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans (pow_le_pow_left₀ (pow_nonneg pos _) (decay_half hd) L)
  rw [one_div,inv_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hl)

#print axioms decay_cut

end
end SampleCompression.SeedResearch.Rate
