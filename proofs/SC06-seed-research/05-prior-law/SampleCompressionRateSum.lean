import SampleCompressionRateSingle

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! De-amortize any finite product scheme, with an additive cost
doubly logarithmic in the size of the underlying domain. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {r n b a : ℕ}

theorem weighted_lower {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : Compressible (Copies H n) a) (w : Cases H → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ d : Table X, z^a*(∑ i, w i)^n ≤
      (∑ i, w i * ∑ T, prize z i.val T (d T))^n := by
  obtain ⟨d,ok⟩ := reward_full hz hz1 hc
  exact joint_bill (fun i : Cases H => prize z i.val) (fun _ => prize_nonneg hz _)
    w hw (readout d) _ ok

theorem power_wins {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hn : 0 < n) (hc : Compressible (Copies H n) a) (small : a ≤ r*n) :
    Wins H z (z^r) := by
  intro w hw
  obtain ⟨d,good⟩ := weighted_lower hz hz1 hc w hw
  refine ⟨d,?_⟩
  have hs : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hp : (z^r * ∑ i, w i)^n ≤
      (∑ i, w i * ∑ T, prize z i.val T (d T))^n := by
    rw [mul_pow,← pow_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz hz1 small)
      (pow_nonneg hs _)) good
  by_contra! bad
  have non : 0 ≤ ∑ i, w i * ∑ T, prize z i.val T (d T) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
      (Finset.sum_nonneg fun T _ => prize_nonneg hz _ _ _)
  exact hp.not_gt (pow_lt_pow_left₀ bad non hn.ne')

theorem power_cover (hn : 0 < n) (hc : Compressible (Copies H n) a)
    (small : a ≤ r*n) : Covered H r := by
  apply covered_of_wins
  intro u hu
  have lo : (16:ℝ) ≤ u := by exact_mod_cast hu
  exact power_wins (disc_nonneg _) ((disc_small lo).trans
    ((inv_le_one₀ (by linarith : (0:ℝ) < u)).mpr (by linarith))) hn hc small

theorem from_power (hn : 0 < n) (hc : Compressible (Copies H n) a)
    (small : a ≤ r*n) (hX : Fintype.card X ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(6*r+b+10)) := size_bound (power_cover hn hc small) hX

theorem from_power_linear {d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hc : Compressible (Copies H n) a) (small : a ≤ r*d*n)
    (hX : Fintype.card X ≤ 2^(2^(b*d) : ℕ)) :
    Compressible H ((16*(6*r+b+10))*d) := by
  apply SideInformation.compressible_mono (from_power hn hc small hX)
  nlinarith

#print axioms weighted_lower
#print axioms power_cover
#print axioms from_power
#print axioms from_power_linear

end
end SampleCompression.SeedResearch.Rate
