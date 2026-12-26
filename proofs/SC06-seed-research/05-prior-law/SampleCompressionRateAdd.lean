import SampleCompressionRateRepair

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {S T U : Sample X} {H : Set (X → Bool)}
  {D : ℕ} {z w : ℝ}

lemma pay_all (q : Sample X → Law X) (hne : 0 < S.card)
    (pd : 0 < D) (hz : 0 ≤ z) (hz' : z ≤ 1) (cond : 6 ≤ (D:ℝ)*z^2)
    (hw : 0 ≤ w) (lo : w ≤ z/3) (sub : T ⊆ S) :
    w^T.card * (q T).accurate S (equip S) (1-(D:ℝ)⁻¹) ≤
      ∑ U ∈ S.powerset, (z/2)^U.card * contribution q S T U := by
  unfold Law.accurate contribution
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := S.powerset)]
  refine Finset.sum_le_sum fun f _ => ?_
  let e := (errors f S).card
  have up := output_weight hz hz' sub le_rfl (q T) f e
  rw [ite_eq_left (show (errors f S).card ≤ e from le_rfl),pow_add,mul_assoc
    ((z/3)^T.card) ((z/3)^e)] at up
  apply le_trans _ up
  split
  · rename_i a
    have cc := cover_errors hz cond (equip_count hne pd f a)
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hw lo T.card).trans (le_mul_of_one_le_right (by positivity) cc))
      ((q T).nonneg f)
  rw [mul_zero]
  exact mul_nonneg (by positivity) ((q T).nonneg _)

theorem all_messages (q : Sample X → Law X) (hs : Realizable H S) (hne : 0 < S.card)
    (pd : 0 < D) (hz : 0 ≤ z) (hz' : z ≤ 1) (cond : 6 ≤ (D:ℝ)*z^2)
    (hw : 0 ≤ w) (lo : w ≤ z/3) {R : Sample X} (sub : R ⊆ S) :
    (∑ T ∈ R.powerset, w^T.card * (q T).accurate S (equip S) (1-(D:ℝ)⁻¹)) ≤
      ∑ U ∈ S.powerset, z^U.card*(corrected q U).hit S := by
  apply le_trans (Finset.sum_le_sum fun T ht => pay_all q hne pd hz hz' cond hw lo
    ((Finset.mem_powerset.mp ht).trans sub))
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun U hu => ?_
  rw [← Finset.mul_sum,div_pow,div_eq_mul_inv,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (joint_correction q hs (Finset.mem_powerset.mp hu))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ h => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h).trans sub)
  intro T _ _
  apply Finset.sum_nonneg
  intro f _
  split
  · exact (q T).nonneg f
  · exact le_rfl

#print axioms all_messages

end
end SampleCompression.SeedResearch.Rate
