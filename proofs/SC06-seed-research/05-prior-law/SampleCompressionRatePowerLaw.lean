import SampleCompressionRateCorrection

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! One probability table works for every discount and every
admissible witness, even when errors vary with the output function. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {S T : Sample X}
  {z : ℝ} {k e : ℕ}

lemma output_weight (hz : 0 ≤ z) (hz' : z ≤ 1) (sub : T ⊆ S) (ht : T.card ≤ k)
    (q : Law X) (f : X → Bool) (e : ℕ) :
    (z/3)^(k+e)*(1+z/2)^S.card * (if (errors f S).card ≤ e then q.prob f else 0) ≤
      ∑ U ∈ S.powerset, (z/2)^U.card *
        (if T ∪ errors f S ⊆ U then q.prob f else 0) := by
  have sub' : T ∪ errors f S ⊆ S := Finset.union_subset sub (Finset.filter_subset _ _)
  have eq (U : Sample X) :
      (z/2)^U.card * (if T ∪ errors f S ⊆ U then q.prob f else 0) =
      (if T ∪ errors f S ⊆ U then (z/2)^U.card else 0) * q.prob f := by
    split <;> simp
  simp_rw [eq]
  rw [← Finset.sum_mul]
  have mass : (∑ U ∈ S.powerset, if T ∪ errors f S ⊆ U then (z/2)^U.card else 0) =
      (z/2)^(T ∪ errors f S).card*(1+z/2)^(S.card-(T ∪ errors f S).card) := by
    apply Eq.trans _ (padding_sum sub' (z/2))
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases h : T ∪ errors f S ⊆ U <;> simp [h]
  rw [mass]
  split
  · rename_i he
    have h := (Finset.card_union_le T (errors f S)).trans (Nat.add_le_add ht he)
    exact mul_le_mul_of_nonneg_right (mass_scale hz hz' (Finset.card_le_card sub') h) (q.nonneg f)
  rw [mul_zero]
  exact mul_nonneg (by positivity) (q.nonneg f)

theorem corrected_bound (hz : 0 ≤ z) (hz' : z ≤ 1)
    (q : Sample X → Law X) (hs : Realizable H S) (sub : T ⊆ S) (ht : T.card ≤ k)
    (e : ℕ) :
    (z/3)^(k+e)*(1+z/2)^S.card * (q T).near S e ≤
      ∑ U ∈ S.powerset, z^U.card*(corrected q U).hit S := by
  unfold Law.near
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun f _ => output_weight hz hz' sub ht (q T) f e)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun U hu => ?_
  rw [← Finset.mul_sum,div_pow,div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (corrected_hit q hs (Finset.mem_powerset.mp hu) T)
    (by positivity)

theorem Relaxed.uniform (h : Relaxed H k e) :
    ∃ q : Sample X → Law X, ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      ∀ S, Realizable H S → (z/3)^(k+e+k) ≤ ∑ U ∈ S.powerset, z^U.card*(q U).hit S := by
  obtain ⟨q,ok⟩ := h
  refine ⟨corrected q,fun z hz hz' S hs => ?_⟩
  obtain ⟨T,sub,ht,hit⟩ := ok S hs
  exact (boosted hz hz' (Law.near_nonneg _ _ _) hit _).trans
    (corrected_bound hz hz' q hs sub ht e)

#print axioms corrected_bound
#print axioms Relaxed.uniform

end
end SampleCompression.SeedResearch.Rate
