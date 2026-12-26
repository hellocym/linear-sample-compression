import SampleCompressionRateExpectation

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {S : Sample X} {μ : X × Bool → ℝ}
  {q : Kernel X} {a z c : ℝ}

/-- Extract a subset of at most m observations with very little total
discounted mass remaining. All keys are tested simultaneously. -/
theorem Restricted.subsample (h : Restricted S μ a c q) (w : Weights S μ)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (m : ℕ) :
    ∃ R : Sample X, R ⊆ S ∧ R.card ≤ m ∧ loadSum q z R ≤ (a+z)^m*c := by
  induction m generalizing q c with
  | zero =>
    refine ⟨∅,Finset.empty_subset _,le_rfl,?_⟩
    have fits (f : X → Bool) : Fits f ∅ := fun _ _ hb => False.elim (by simp at hb)
    simpa [loadSum,survives,fits] using h.total ∅
  | succ m ih =>
    obtain ⟨R,sub,card,bnd⟩ := ih (h.next w ha hz)
    obtain ⟨x,hx,ok⟩ := w.low _ _ (train_average h w hz R)
    refine ⟨insert x R,Finset.insert_subset hx sub,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ card),ok.trans ?_⟩
    rw [pow_succ,mul_assoc]
    exact bnd

theorem Restricted.all_keys (h : Restricted S μ a c q) (w : Weights S μ)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hz' : z ≤ 1) (m k : ℕ) :
    ∃ R : Sample X, R ⊆ S ∧ R.card ≤ m ∧
      ∀ T : Sample X, T ⊆ R → T.card ≤ k → z^k * survives q T R ≤ (a+z)^m*c := by
  obtain ⟨R,sub,sz,lo⟩ := h.subsample w ha hz m
  refine ⟨R,sub,sz,fun T Tsub Tsz => le_trans ?_ lo⟩
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz hz' Tsz)
    (survives_nonneg q h.nonneg T R))
  exact Finset.single_le_sum (f := fun U => z^U.card * survives q U R)
    (fun U _ => mul_nonneg (by positivity) (survives_nonneg q h.nonneg U R))
    (Finset.mem_powerset.mpr Tsub)

#print axioms Restricted.subsample
#print axioms Restricted.all_keys

end
end SampleCompression.SeedResearch.Rate
