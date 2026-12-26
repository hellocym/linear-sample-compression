import SampleCompressionRateWeightedBound

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! The full contribution can be counted for every key simultaneously.
This permits transfer from a cover tested only on short samples. -/
variable {X : Type} [Fintype X] {S T U : Sample X} {H : Set (X → Bool)}
  {D : ℕ} {z w : ℝ}

def contribution (q : Sample X → Law X) (S T U : Sample X) :=
  ∑ f, if T ∪ errors f S ⊆ U then (q T).prob f else 0

lemma joint_correction (q : Sample X → Law X) (hs : Realizable H S) (sub : U ⊆ S) :
    ((2:ℝ)^U.card)⁻¹ * (∑ T ∈ S.powerset, contribution q S T U) ≤
      (corrected q U).hit S := by
  unfold corrected
  apply le_trans _ (pad_hit _ _ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have eq : ∑ T ∈ U.powerset, contribution q S T U =
      ∑ T ∈ S.powerset, contribution q S T U := by
    apply Finset.sum_subset (show U.powerset ⊆ S.powerset from fun _ hx => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hx).trans sub))
    intro T _ h
    have no (f : X → Bool) : ¬ T ∪ errors f S ⊆ U :=
      fun hh => h (Finset.mem_powerset.mpr (Finset.subset_union_left.trans hh))
    simp [contribution,no]
  rw [← eq]
  exact Finset.sum_le_sum fun T _ => correct_hit (q T) hs sub T

omit [Fintype X] in
lemma equip_count (hne : 0 < S.card) (pd : 0 < D) (f : X → Bool)
    (a : 1-(D:ℝ)⁻¹ ≤ agreeMass S (equip S) f) :
    D*(errors f S).card ≤ S.card := by
  have l : ((errors f S).card:ℝ)*(S.card:ℝ)⁻¹ ≤ (D:ℝ)⁻¹ := by linarith [equip_sum hne f]
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_comm] at l
  exact_mod_cast l

lemma cover_errors {m e : ℕ} (hz : 0 ≤ z) (cond : 6 ≤ (D:ℝ)*z^2) (err : D*e ≤ m) :
    1 ≤ (z/3)^e * (1+z/2)^m := by
  have b := one_add_mul_le_pow (show -2 ≤ z/2 by linarith) D
  have l : 1 ≤ z/3*(1+z/2)^D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity))
    nlinarith
  have le := one_le_pow₀ (n := e) l
  rw [mul_pow,← pow_mul] at le
  exact le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) err)
    (by positivity))

#print axioms joint_correction
#print axioms cover_errors

end
end SampleCompression.SeedResearch.Rate
