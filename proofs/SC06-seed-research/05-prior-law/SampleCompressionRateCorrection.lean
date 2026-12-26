import SampleCompressionRateAccuracy

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Polynomial hit probabilities can be absorbed into the weighted
count of extensions of a small key. -/
variable {m a b k : ℕ} {z : ℝ}

lemma mass_scale (hz : 0 ≤ z) (hz' : z ≤ 1) (ha : a ≤ m) (hb : a ≤ b) :
    (z/3)^b * (1+z/2)^m ≤ (z/2)^a * (1+z/2)^(m-a) := by
  have h : z/3*(1+z/2) ≤ z/2 := by nlinarith
  calc
    _ ≤ (z/3)^a * (1+z/2)^m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (by linarith) hb)
        (by positivity)
    _ = (z/3*(1+z/2))^a * (1+z/2)^(m-a) := by
      rw [mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le ha]
    _ ≤ _ := by gcongr

lemma polynomial_scale (hz : 0 ≤ z) (hz' : z ≤ 1) (k m : ℕ) :
    (z/3)^k * (((m/k : ℕ):ℝ)+2)^k ≤ (1+z/2)^m := by
  let x := m/k
  have aux (i : ℕ) : 1+(i:ℝ)*(z/2) ≤ (1+z/2)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right ih hz,show 0 ≤ (i:ℝ)*z^2 by positivity]
  rw [← mul_pow]
  have h : z/3*((x:ℝ)+2) ≤ (1+z/2)^x := by
    apply le_trans _ (aux x)
    nlinarith [show 0 ≤ (x:ℝ)*z by positivity]
  calc
    _ ≤ ((1+z/2)^x)^k := pow_le_pow_left₀ (by positivity) h _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (Nat.div_mul_le_self _ _)

lemma boosted {p : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 0 ≤ p)
    (hit : 1 ≤ (((m/k : ℕ):ℝ)+2)^k * p) (b : ℕ) :
    (z/3)^(b+k) ≤ (z/3)^b * (1+z/2)^m * p := by
  rw [pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (z/3)^k * ((((m/k : ℕ):ℝ)+2)^k * p) := le_mul_of_one_le_right (by positivity) hit
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (polynomial_scale hz hz' k m) hp

#print axioms mass_scale
#print axioms boosted

end
end SampleCompression.SeedResearch.Rate
