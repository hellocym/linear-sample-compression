import SampleCompressionRateMenus

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {X : Type} {n t : ℕ} {S : Sample X}

lemma count_errors (hn : 0 < n) (P : Fin n → Prop) [DecidablePred P]
    (h : avg (fun i => bit (P i)) ≤ (1/2:ℚ)^t) :
    (2:ℝ)^t * (∑ i, if P i then (1:ℝ) else 0) ≤ n := by
  have eq (i : Fin n) : bit (P i) = if P i then 1 else 0 := by by_cases e : P i <;> simp [e]
  unfold avg at h
  simp_rw [eq] at h
  rw [Fintype.card_fin,one_div,inv_pow,div_le_iff₀ (by positivity),
    ← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm] at h
  rw [Finset.sum_boole] at h ⊢
  exact_mod_cast h

lemma average_error (hn : 0 < n) (f : Fin n → X → Bool)
    (lo : ∀ x ∈ S, avg (fun i => bit (f i x.1 ≠ x.2)) ≤ (1/2:ℚ)^t)
    (μ : X × Bool → ℝ) (pos : ∀ x ∈ S, 0 ≤ μ x) :
    ∃ i, (2:ℝ)^t * ∑ x ∈ errors (f i) S, μ x ≤ ∑ x ∈ S, μ x := by
  have ne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  suffices h : (∑ i, (2:ℝ)^t * ∑ x ∈ errors (f i) S, μ x) ≤
      ∑ _ : Fin n, ∑ x ∈ S, μ x by
    obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
    exact ⟨i,hi⟩
  unfold errors
  simp_rw [Finset.sum_filter]
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have eq (i : Fin n) : (if f i x.1 ≠ x.2 then μ x else 0) =
      (if f i x.1 ≠ x.2 then (1:ℝ) else 0)*μ x := by split <;> simp
  simp_rw [eq]
  rw [← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (count_errors hn _ (lo x hx)) (pos x hx)

#print axioms average_error

end Resampling

end
end SampleCompression.SeedResearch.Rate
