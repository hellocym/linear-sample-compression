import SampleCompressionRatePrecision

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

/-! The same randomized table covers every discount, with explicit
scale-dependent exponent. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {t d e m : ℕ} {z : ℝ}

lemma recover_cost (hz : 0 ≤ z) (cond : 6 ≤ (2:ℝ)^t * z^2) (err : 2^t*e ≤ m) :
    1 ≤ (z/3)^e * (1+z/2)^m := by
  have b := one_add_mul_le_pow (show -2 ≤ z/2 by linarith) (2^t)
  push_cast at b
  have l : 1 ≤ z/3*(1+z/2)^(2^t) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity))
    nlinarith
  have le := one_le_pow₀ (n := e) l
  rw [mul_pow,← pow_mul] at le
  exact le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) err)
    (by positivity))

lemma perfect (S : Sample X) (g : X → Bool) :
    (point g).near S (errors g S).card = 1 := by
  unfold Law.near
  rw [Finset.sum_eq_single g]
  · simp [point]
  · intro f _ ne
    simp [point,ne]
  · simp

theorem universal_cover (hd : VCAtMost H d) (hp : 0 < d) :
    ∃ q : Sample X → Law X, ∀ z : ℝ, 0 < z → z ≤ 1 →
      ∀ t : ℕ, 0 < t → 6 ≤ (2:ℝ)^t*z^2 →
      ∀ S, Realizable H S →
      (z/3)^cost d t ≤ ∑ U ∈ S.powerset, z^U.card*(q U).hit S := by
  obtain ⟨R,h⟩ := series hd hp
  let q := fun U => point (R U)
  refine ⟨corrected q,fun z hz hz' t ht cond S hs => ?_⟩
  obtain ⟨T,sub,sz,low⟩ := h.approx ht hs (fun _ => 1) (fun _ _ => by norm_num)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at low
  have err : 2^t*(errors (R T) S).card ≤ S.card := by exact_mod_cast low
  apply le_trans _ (corrected_bound hz.le hz' q hs sub sz (errors (R T) S).card)
  unfold q
  rw [perfect,mul_one,pow_add,mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (recover_cost hz.le cond err)

#print axioms universal_cover

end Resampling

end
end SampleCompression.SeedResearch.Rate
