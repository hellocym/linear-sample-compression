import SampleCompressionRateCutoff

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Only an intermediate range of discounts can need testing. The
large-discount end is covered by resampling, and the small-discount
end by one law on the original classifiers. -/
open Resampling
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {d u a r b : ℕ}

lemma enough_steps (hu : 16 ≤ u) (ha : Band u a) :
    6 ≤ (2:ℝ)^(27+8*a) * testWeight u ^ 2 := by
  let N := 4096*u^4
  have h0 : 0 < u := by omega
  have hn : (0:ℝ) < N := by unfold N; positivity
  have h : (N:ℝ) ≤ (2:ℝ)^(12+4*a) := by exact_mod_cast test_log ha.1
  rw [(test_eq u).1,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 8 * ((2:ℝ)^(12+4*a))^2 :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ hn.le h 2) (by positivity) (by norm_num)
    _ = _ := by
      rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_add]
      congr 1
      omega

def Middle (H : Set (X → Bool)) (d r : ℕ) :=
  ∀ u : ℕ, 16 ≤ u → ∀ a, Band u a →
    r < 2*cost d (27+8*a) → (4096*u^4)^r < Fintype.card H →
    ShortCover H (testWeight u) r (testLength u a r)

theorem middle_iff (hd : VCAtMost H d) (hp : 0 < d) :
    Middle H d r ↔ Tests H r := by
  refine ⟨?_,fun h u hu a ha _ _ => h u hu a ha⟩
  intro mid u hu a ha
  have up : 0 < u := by omega
  by_cases row : Fintype.card H ≤ (4096*u^4)^r
  · rw [(test_eq u).1]
    exact small_population (by positivity) row _
  by_cases small : 2*cost d (27+8*a) ≤ r
  · have pos : 0 < testWeight u := by rw [(test_eq u).1]; positivity
    have le : testWeight u ≤ 1/3 := by
      rw [(test_eq u).1,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      have h : (1:ℝ) ≤ u := by exact_mod_cast up
      push_cast
      linarith [one_le_pow₀ h (n := 4)]
    obtain ⟨q,ok⟩ := universal_cover hd hp
    refine ⟨q,fun S hs _ => ?_⟩
    exact (pow_le_pow_of_le_one pos.le (by linarith) small).trans
      ((scale_down pos.le le _).trans (ok _ pos (by linarith) _ (by omega)
        (enough_steps hu ha) S hs))
  exact mid u hu a ha (lt_of_not_ge small) (lt_of_not_ge row)

theorem middle_size (hd : VCAtMost H d) (hp : 0 < d) (mid : Middle H d r)
    (hn : Fintype.card X ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(18*r+b+16)) :=
  ((middle_iff hd hp).mp mid).size hn

#print axioms enough_steps
#print axioms middle_iff
#print axioms middle_size

end
end SampleCompression.SeedResearch.Rate
