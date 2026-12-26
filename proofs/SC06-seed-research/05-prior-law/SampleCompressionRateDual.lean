import SampleCompressionRateLimit

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Relate the dual game to discounted covering. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {c z : ℝ}

lemma prize_sum (d : Table X) (S : Sample X) :
    (∑ T, prize z S T (d T)) =
      ∑ T ∈ S.powerset, z^T.card * (if Fits (d T) S then 1 else 0) := by
  have eq : (∑ T ∈ S.powerset, prize z S T (d T)) = ∑ T, prize z S T (d T) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro T _ h
    have e : ¬ T ⊆ S := fun h1 => h (Finset.mem_powerset.mpr h1)
    simp [prize,e]
  rw [← eq]
  apply Finset.sum_congr rfl
  intro T hT
  simp [prize,Finset.mem_powerset.mp hT]

theorem Wins.cover (h : Wins H z c) (hz : 0 ≤ z) :
    ∃ q : Sample X → Law X, ∀ S, Realizable H S →
      c ≤ ∑ T ∈ S.powerset, z^T.card * (q T).hit S := by
  obtain ⟨p,hp,win⟩ := finite_game
    (fun (i : Cases H) (d : Table X) => ∑ T, prize z i.val T (d T)) c h
  refine ⟨marginal p hp,fun S hS => ?_⟩
  apply (win ⟨S,hS⟩).trans
  change (∑ d, p d * ∑ T, prize z S T (d T)) ≤ _
  simp_rw [prize_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro T _
  apply le_trans _ (mul_le_mul_of_nonneg_left (marginal_hit p hp S T) (pow_nonneg hz _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ => by rw [mul_left_comm]

theorem covered_of_wins {r : ℕ}
    (h : ∀ u : ℕ, 16 ≤ u → Wins H (discount u) (discount u^r)) : Covered H r :=
  fun u hu => (h u hu).cover (disc_nonneg u)

#print axioms Wins.cover

end
end SampleCompression.SeedResearch.Rate
