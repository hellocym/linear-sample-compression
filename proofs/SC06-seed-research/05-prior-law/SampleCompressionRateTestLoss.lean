import SampleCompressionRateLearner

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {A : Type} [Fintype A] [Nonempty A] {d : ℕ}

lemma lower_moment (m : ℕ) (x : A → ℚ) (hx : ∀ a, 0 ≤ x a)
    (h : 6/5 ≤ avg x) : (6/5:ℚ)^m ≤ avg (fun a => (x a)^m) := by
  have pt (a : A) :
      (6/5:ℚ)^m * (1 + (m:ℚ) * (x a*(5/6) + (-1))) ≤ (x a)^m := by
    have l : -2 ≤ x a*(5/6)+(-1) := by linarith [hx a]
    apply le_trans (mul_le_mul_of_nonneg_left (one_add_mul_le_pow l m) (by positivity))
    rw [← mul_pow]
    exact le_of_eq (congrArg (· ^ m) (by ring))
  apply le_trans _ (avg_le pt)
  simp_rw [mul_comm (x _) ((5/6):ℚ)]
  rw [avg_mul,avg_add,avg_const,avg_mul,avg_add,avg_mul,avg_const]
  apply le_mul_of_one_le_right (by positivity)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))

lemma test_score (hd : 0 < d) (x : A → ℚ) (hx : ∀ a, 0 ≤ x a)
    (h : avg (fun a => (x a)^(64*d)) ≤ (16:ℚ)^d*(17/16)^(64*d*2)) :
    avg x < 6/5 := by
  by_contra! bad
  have lim := (lower_moment _ x hx bad).trans h
  rw [mul_right_comm 64 d 2,pow_mul,pow_mul (17/16:ℚ),← mul_pow] at lim
  exact (pow_lt_pow_left₀ (by norm_num : (16:ℚ)*(17/16)^(64*2) < (6/5)^64)
    (by positivity) hd.ne').not_ge lim

#print axioms test_score

end Resampling

end
end SampleCompression.SeedResearch.Rate
