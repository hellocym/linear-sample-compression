import SampleCompressionRateTail

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Pad a short key using extra observations from the sample.
A k-point message may be used for every key contained in it. -/
variable {A : Type} {S T : Finset A} {k u r : ℕ}

lemma sub_sum (w : Finset A → ℝ) :
    (∑ U ∈ S.powersetCard k, ∑ T ∈ U.powerset, w T) =
    ∑ T ∈ S.powerset, (((S.powersetCard k).filter (T ⊆ ·)).card:ℝ)*w T := by
  calc
    _ = ∑ U ∈ S.powersetCard k, ∑ T ∈ S.powerset, if T ⊆ U then w T else 0 := by
      apply Finset.sum_congr rfl
      intro U hU
      have su := (Finset.mem_powersetCard.mp hU).1
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨fun h => ⟨h.trans su,h⟩,And.right⟩
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun T _ => by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem extend (hu : 16 ≤ u) (hm : u*k ≤ S.card)
    (hs : S.card ≤ 2*u*k) (hk : 4*r+1 ≤ k)
    (w : Finset A → ℝ) (hn : ∀ T, 0 ≤ w T) (hw : ∀ T, w T ≤ 1)
    (hh : discount u^r ≤ ∑ T ∈ S.powerset, discount u^T.card*w T) :
    (u:ℝ)^k*(discount u^r/2) ≤
      ∑ U ∈ S.powersetCard k, ∑ T ∈ U.powerset, w T := by
  have hu' : (16:ℝ) ≤ u := by exact_mod_cast hu
  have hp : (0:ℝ) < u := by linarith
  have small := short_mass hu' (by exact_mod_cast hs : (S.card:ℝ) ≤ 2*(u:ℝ)*k) hk w hw hh
  refine (mul_le_mul_of_nonneg_left small (pow_nonneg hp.le k)).trans ?_
  rw [sub_sum,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun T : Finset A => T.card ≤ k) S.powerset) (fun T _ _ => mul_nonneg (by positivity) (hn T)))
  apply Finset.sum_le_sum
  intro T hT
  obtain ⟨ht,le⟩ := Finset.mem_filter.mp hT
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hn T)
  calc
    _ ≤ (u:ℝ)^k * (u:ℝ)⁻¹^T.card :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (disc_nonneg u) (disc_small hu') _) (by positivity)
    _ = (u:ℝ)^(k-T.card) := by rw [inv_pow,← pow_sub₀ _ hp.ne' le]
    _ ≤ _ := by exact_mod_cast extension_count (Finset.mem_powerset.mp ht) le (by omega) hm

#print axioms extend

end
end SampleCompression.SeedResearch.Rate
