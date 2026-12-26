import SampleCompressionRateKey

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! The geometric scale used to select a probability distribution
requires no side information. -/
variable {X : Type} [Fintype X] {r m i : ℕ}

lemma scale_cost (hr : 0 < r) (x u : ℝ) (hx : 2 ≤ x) (hu : 16 ≤ u)
    (hmax : 4*u ≤ 32*x) :
    2 * 4^(5*r) * (4*u)^(2*r) * x^2 ≤ x^(32*r) := by
  have px : 0 < x := by linarith
  have pu : 0 < u := by linarith
  calc
    _ ≤ 2 * 4^(5*r) * (32*x)^(2*r) * x^2 := by gcongr
    _ = 2^(20*r+1) * x^(2*r+2) := by
      rw [mul_pow,show (4:ℝ) = 2^2 by norm_num,show (32:ℝ) = 2^5 by norm_num,← pow_mul,← pow_mul]
      ring
    _ ≤ x^(20*r+1) * x^(2*r+2) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)

lemma scaled_hit (hr : 0 < r) {x u y p : ℝ} (hx : 2 ≤ x) (hu : 16 ≤ u)
    (hmax : 4*u ≤ 32*x) (hy : 0 ≤ y)
    (lo : discount u^r/2 ≤ 4^(5*r)*y) (add : (x^2)⁻¹*y ≤ p) :
    1 ≤ x^(32*r)*p := by
  have px : 0 < x := by linarith
  have pu : 0 < u := by linarith
  have t : 1 ≤ (2*4^(5*r)*(4*u)^(2*r)*x^2)*((x^2)⁻¹*y) := by
    rw [discount, inv_pow,← pow_mul] at lo
    field_simp at lo ⊢
    linarith
  exact t.trans (mul_le_mul (scale_cost hr x u hx hu hmax) add
    (mul_nonneg (by positivity) hy) (by positivity))

lemma scale_size (hr : 0 < r) (m : ℕ) :
    m ≤ 2*(16+4*(m/(32*r)))*(5*r) := by
  have pos : 0 < 32*r := by omega
  have h : m < (m/(32*r)+1)*(32*r) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  nlinarith

#print axioms scaled_hit

end
end SampleCompression.SeedResearch.Rate
