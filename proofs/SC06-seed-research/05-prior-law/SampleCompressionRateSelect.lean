import SampleCompressionRateMix

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Select one output for each complete message. The argument uses
finite products and sums, with no stochastic axioms or oracle. -/
variable {X : Type} [Fintype X] {k : ℕ}
abbrev Table (X : Type) := Sample X → X → Bool

def miss (q : Sample X → Law X) (S : Sample X) (k : ℕ) (U : Sample X)
    (f : X → Bool) : ℝ :=
  if U ∈ S.powersetCard k ∧ Fits f S then 0 else (q U).prob f

lemma miss_pos (q : Sample X → Law X) (S : Sample X) (k : ℕ) (U : Sample X)
    (f : X → Bool) : 0 ≤ miss q S k U f := by
  unfold miss
  split
  · exact le_rfl
  · exact Law.nonneg _ _

lemma failure (q : Sample X → Law X) (S : Sample X) (k : ℕ) :
    (∑ d : Table X, ∏ U, miss q S k U (d U)) ≤ Real.exp (-score q S k) := by
  rw [← Fintype.prod_sum (κ := fun _ : Sample X => X → Bool) (miss q S k)]
  have outside (U : Sample X) (_ : U ∈ Finset.univ) (h : U ∉ S.powersetCard k) :
      (∑ f, miss q S k U f) = 1 := by simp [miss,h,Law.total]
  rw [← Finset.prod_subset (Finset.subset_univ _) outside,score,
    ← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun f _ => miss_pos _ _ _ i f)
  intro U hU
  have eq : (∑ f, miss q S k U f) + (q U).hit S = 1 := by
    unfold Law.hit
    rw [← Finset.sum_add_distrib,← (q U).total]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : Fits f S <;> simp [miss,hU,h]
  exact le_trans (by linarith : (∑ f, miss q S k U f) ≤ -(q U).hit S + 1)
    (Real.add_one_le_exp _)

theorem select_table (q : Sample X → Law X) (B : Finset (Sample X))
    (ok : ∑ S ∈ B, Real.exp (-score q S k) < 1) :
    ∃ d : Table X, ∀ S ∈ B, ∃ U ∈ S.powersetCard k, Fits (d U) S := by
  by_contra! hn
  have tot : (∑ d : Table X, ∏ U, (q U).prob (d U)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Sample X => X → Bool) (fun U => (q U).prob)]
    simp [Law.total]
  apply ok.not_ge
  rw [← tot]
  calc
    _ ≤ ∑ d : Table X, ∑ S ∈ B, ∏ U, miss q S k U (d U) := by
      apply Finset.sum_le_sum
      intro d _
      obtain ⟨S,hS,none⟩ := hn d
      refine le_trans ?_ (Finset.single_le_sum (f := fun S => ∏ U, miss q S k U (d U))
        (fun _ _ => Finset.prod_nonneg (fun _ _ => miss_pos _ _ _ _ _)) hS)
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro U _
      exact (ite_eq_right (show ¬ (U ∈ S.powersetCard k ∧ Fits (d U) S)
        from fun h => none U h.1 h.2)).symm
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun S _ => failure q S k

#print axioms select_table

end
end SampleCompression.SeedResearch.Rate
