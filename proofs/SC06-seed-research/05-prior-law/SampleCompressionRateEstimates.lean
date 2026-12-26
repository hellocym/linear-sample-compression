import SampleCompressionRateConfidence

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {D k m : ℕ} {b y p : ℝ}

lemma decay_many (hd : 2 ≤ D) (hk : 0 < k) (hb : 0 ≤ b)
    (hbad : ((2*D:ℝ)⁻¹)^k*b ≤
      (1-(D:ℝ)⁻¹+(2*D:ℝ)⁻¹)^(D^2*16*k)*1) :
    2*((D:ℝ)^7)^k*b ≤ 1 := by
  have pD : (2:ℝ) ≤ D := by exact_mod_cast hd
  have pos : (0:ℝ) < D := by linarith
  have le : (2:ℝ) ≤ 2^k := le_self_pow₀ (by norm_num) (by omega)
  have hp : 0 ≤ 1-(D:ℝ)⁻¹+(2*D:ℝ)⁻¹ := add_nonneg
    (sub_nonneg.mpr ((inv_le_one₀ pos).mpr (by linarith))) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2*D:ℝ)⁻¹)^k)
  rw [mul_one,pow_mul] at hbad
  calc
    _ = 2*((D:ℝ)^7)^k*(((2*D:ℝ)⁻¹)^k*b) := by ring
    _ ≤ 2^k*((D:ℝ)^7)^k*((1-(D:ℝ)⁻¹+(2*D:ℝ)⁻¹)^(D^2*16))^k := by gcongr
    _ ≤ _ := by
      rw [← mul_pow,← mul_pow,mul_one]
      exact pow_le_pow_left₀ (by positivity) (decay_unit hd) _

lemma transfer_weight (hd : 2 ≤ D) (hk : 0 < k) (hm : m ≤ D^2*16*k)
    (hy : 0 ≤ y) (hp : 0 ≤ p) (fit : 1 ≤ (((m/k:ℕ):ℝ)+2)^k*y)
    (split : y ≤ b+p) (bad : 2*((D:ℝ)^7)^k*b ≤ 1) :
    1 ≤ (D:ℝ)^(8*k)*p := by
  have low : 1 ≤ ((D:ℝ)^7)^k*(b+p) :=
    fit.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (scale_seven hd hk hm) _) split
      hy (by positivity))
  have two : (2:ℝ) ≤ (D:ℝ)^k := by
    have h : (2:ℝ) ≤ D := by exact_mod_cast hd
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  calc
    _ ≤ 2*((D:ℝ)^7)^k*p := by linarith
    _ ≤ (D:ℝ)^k*((D:ℝ)^7)^k*p := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add,show k+7*k = 8*k by omega]

#print axioms decay_many
#print axioms transfer_weight

end
end SampleCompression.SeedResearch.Rate
