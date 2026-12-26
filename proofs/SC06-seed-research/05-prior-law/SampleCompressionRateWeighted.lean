import SampleCompressionRateWeight

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {S : Sample X} {k : ℕ}

def equip (S : Sample X) (_ : X × Bool) : ℝ := (S.card:ℝ)⁻¹

omit [Fintype X] in
lemma equip_weights (hs : 0 < S.card) : Weights S (equip S) := by
  have pos : (0:ℝ) < S.card := by exact_mod_cast hs
  exact ⟨fun _ _ => by unfold equip; positivity,by simp [equip,ne_of_gt pos]⟩

omit [Fintype X] in
lemma equip_sum (hs : 0 < S.card) (f : X → Bool) :
    agreeMass S (equip S) f + ((errors f S).card:ℝ)*(S.card:ℝ)⁻¹ = 1 := by
  have aux : ((errors f S).card:ℝ)*(S.card:ℝ)⁻¹ =
      ∑ x ∈ S, if f x.1 ≠ x.2 then equip S x else 0 := by
    rw [← Finset.sum_filter]
    simp [errors,equip]
  rw [aux,agreeMass,← Finset.sum_add_distrib,← (equip_weights hs).total]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f x.1 = x.2 <;> simp [h]

omit [Fintype X] in
lemma few_errors (hs : 0 < S.card) (hk : 0 < k) (f : X → Bool)
    (h : 1-(((S.card/k:ℕ):ℝ)+2)⁻¹ ≤ agreeMass S (equip S) f) :
    (errors f S).card ≤ k := by
  have low : ((errors f S).card:ℝ)*(S.card:ℝ)⁻¹ ≤ (((S.card/k:ℕ):ℝ)+2)⁻¹ := by
    linarith [equip_sum hs f]
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at low
  have n : (errors f S).card * (S.card/k+2) ≤ S.card := by exact_mod_cast low
  have m : S.card < (S.card/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  by_contra! bad
  nlinarith [Nat.mul_le_mul_left (S.card/k+1) bad.le]

lemma equip_accurate (hs : 0 < S.card) (hk : 0 < k) (p : Law X) :
    p.accurate S (equip S) (1-(((S.card/k:ℕ):ℝ)+2)⁻¹) ≤ p.near S k := by
  apply Finset.sum_le_sum
  intro f _
  split
  · rename_i h
    rw [ite_eq_left (few_errors hs hk f h)]
  split
  · exact p.nonneg f
  · exact le_rfl

#print axioms few_errors
#print axioms equip_accurate

end
end SampleCompression.SeedResearch.Rate
