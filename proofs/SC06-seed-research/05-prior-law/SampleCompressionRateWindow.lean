import SampleCompressionRateTransfer

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {u a r : ℕ}

/-- The smaller discount is the square of the requested discount,
divided by 16. -/
def testWeight (u : ℕ) := discount ((16*u^2 : ℕ) : ℝ)

def testLength (u a r : ℕ) := cutoff (4096*u^4) (12+4*a) r

lemma test_eq (u : ℕ) :
    testWeight u = (((4096*u^4 : ℕ) : ℝ))⁻¹ ∧
    testWeight u = discount u ^ 2 / 16 := by
  unfold testWeight discount
  push_cast
  constructor
  · congr 1; ring
  · by_cases h : (u:ℝ) = 0
    · simp [h]
    field_simp
    ring

lemma test_log (h : u ≤ 2^a) : 4096*u^4 ≤ 2^(12+4*a) := by
  rw [pow_add,mul_comm 4 a,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)

lemma exponent_shift {z : ℝ} (hz : 0 ≤ z) (small : z ≤ 1/16) (r : ℕ) :
    z^(3*r+1) ≤ (z^2/16)^r/2 := by
  have h : z^3 ≤ z^2/16 := by nlinarith [mul_le_mul_of_nonneg_left small (sq_nonneg z)]
  rw [pow_succ,pow_mul,div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h r) (by linarith) hz (by positivity)

theorem test_all (hu : 16 ≤ u) (ha : u ≤ 2^a)
    (h : ShortCover H (testWeight u) r (testLength u a r)) :
    ∃ q : Sample X → Law X, ∀ S, Realizable H S →
      discount u^(3*r+1) ≤ ∑ U ∈ S.powerset, discount u^U.card*(q U).hit S := by
  have uh : (16:ℝ) ≤ u := by exact_mod_cast hu
  have pu : (0:ℝ) < u := by linarith
  have z := disc_nonneg u
  have sm : discount u ≤ 1/16 := (disc_small uh).trans
    (by rw [one_div]; exact (inv_le_inv₀ pu (by norm_num)).mpr uh)
  have cond : 6 ≤ (((2048*u^4:ℕ):ℝ))*discount u^2 := by
    unfold discount
    push_cast
    field_simp
    nlinarith [show 0 < (u:ℝ)^4 by positivity]
  have lo : testWeight u ≤ discount u/3 := by rw [(test_eq u).2]; nlinarith
  obtain ⟨q,ok⟩ := short_transfer (N := 4096*u^4) (D := 2048*u^4)
    (by have h0 : 0 < u := Nat.lt_of_lt_of_le (by decide : 0 < 16) hu; positivity) (by ring) (test_log ha)
    (test_eq u).1 z (by linarith) cond lo h
  exact ⟨q,fun S hs => (exponent_shift z sm r).trans
    (by rw [← (test_eq u).2]; exact ok S hs)⟩

#print axioms test_all

end
end SampleCompression.SeedResearch.Rate
