import SampleCompressionRateDecay

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {S : Sample X} {μ : X × Bool → ℝ}
  {q : Kernel X} {a z c : ℝ}

lemma survives_advance (S : Sample X) (μ : X × Bool → ℝ) (a z : ℝ)
    (q : Kernel X) (T R : Sample X) :
    survives (advance S μ a z q) T R =
    a*survives q T R + z*(∑ x ∈ S, μ x * survives q (insert x T) R) := by
  unfold survives advance
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := S),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases good : Fits f R <;> simp [good]

lemma train_average (h : Restricted S μ a c q) (w : Weights S μ)
    (hz : 0 ≤ z) (R : Sample X) :
    ∑ x ∈ S, μ x * loadSum q z (insert x R) ≤ loadSum (advance S μ a z q) z R := by
  apply le_trans (Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (train_insert q h.nonneg hz R x) (w.nonneg x hx))
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold loadSum
  refine Finset.sum_le_sum fun T _ => ?_
  have eq (x : X × Bool) :
      μ x * (z^T.card*(survives q T (insert x R) + z * survives q (insert x T) R)) =
      z^T.card*(μ x*survives q T (insert x R) + z*(μ x*survives q (insert x T) R)) := by ring
  simp_rw [eq]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,survives_advance]
  exact mul_le_mul_of_nonneg_left (add_le_add (limited_agreement h T R) le_rfl) (by positivity)

omit [Fintype X] in
lemma Weights.low (w : Weights S μ) (g : X × Bool → ℝ)
    (b : ℝ) (h : ∑ x ∈ S, μ x*g x ≤ b) : ∃ x ∈ S, g x ≤ b := by
  have ne : S.Nonempty := by
    by_contra empty
    have t := w.total
    simp [Finset.not_nonempty_iff_eq_empty.mp empty] at t
  obtain ⟨x,hx,mn⟩ := Finset.exists_min_image S g ne
  refine ⟨x,hx,le_trans ?_ h⟩
  calc
    g x = ∑ y ∈ S, μ y*g x := by rw [← Finset.sum_mul,w.total,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (mn y hy) (w.nonneg y hy)

#print axioms train_average
#print axioms Weights.low

end
end SampleCompression.SeedResearch.Rate
