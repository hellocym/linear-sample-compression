import SampleCompressionRateCombine

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {X : Type} {H : Set (X → Bool)} {d t : ℕ} {R : Sample X → X → Bool}
  {S : Sample X}

theorem Series.approx (h : Series H d R) (ht : 0 < t) (hs : Realizable H S)
    (μ : X × Bool → ℝ) (pos : ∀ x ∈ S, 0 ≤ μ x) :
    ∃ U : Sample X, U ⊆ S ∧ U.card ≤ cost d t ∧
      (2:ℝ)^t * ∑ x ∈ errors (R U) S, μ x ≤ ∑ x ∈ S, μ x := by
  by_cases ne : S.Nonempty
  · obtain ⟨n,hn,f,ok,keep⟩ := h t ht S hs ne
    obtain ⟨i,low⟩ := average_error hn f ok μ pos
    obtain ⟨U,sub,sz,good⟩ := keep i ∅ (Finset.empty_subset _) (by simp)
    refine ⟨U,sub,sz,le_trans ?_ low⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨xS,err⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨xS,fun eq => err (good _ xS (Or.inr eq))⟩
    · exact fun x hx _ => pos _ (Finset.mem_filter.mp hx).1
  rw [Finset.not_nonempty_iff_eq_empty.mp ne]
  exact ⟨∅,by simp [errors]⟩

theorem Series.accuracy (h : Series H d R) (ht : 0 < t) (hs : Realizable H S)
    {μ : X × Bool → ℝ} (w : Weights S μ) :
    ∃ U : Sample X, U ⊆ S ∧ U.card ≤ cost d t ∧
      1-((2:ℝ)^t)⁻¹ ≤ agreeMass S μ (R U) := by
  obtain ⟨U,sub,sz,lo⟩ := h.approx ht hs μ w.nonneg
  refine ⟨U,sub,sz,?_⟩
  have eq : agreeMass S μ (R U) + (∑ x ∈ errors (R U) S, μ x) = 1 := by
    rw [agreeMass,errors,Finset.sum_filter,← Finset.sum_add_distrib,← w.total]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases e : R U x.1 = x.2 <;> simp [e]
  rw [w.total,← le_div_iff₀' (by positivity),one_div] at lo
  linarith

theorem Series.exact (h : Series H d R) (ht : 0 < t) (hs : Realizable H S)
    (short : S.card ≤ d*2^t) :
    ∃ U : Sample X, U ⊆ S ∧ U.card ≤ cost d t ∧ Fits (R U) S := by
  by_cases ne : S.Nonempty
  · obtain ⟨n,hn,f,ok,keep⟩ := h t ht S hs ne
    obtain ⟨i,low⟩ := average_error hn f ok (fun _ => 1) (fun _ _ => by norm_num)
    let C := errors (f i) S
    have le : 2^t*C.card ≤ S.card := by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at low
      exact_mod_cast low
    have size : C.card ≤ d := Nat.le_of_mul_le_mul_left
      (le.trans (short.trans_eq (Nat.mul_comm _ _))) (by positivity)
    obtain ⟨U,sub,sz,good⟩ := keep i C (Finset.filter_subset _ _) size
    refine ⟨U,sub,sz,fun x y hy => good (x,y) hy ?_⟩
    by_cases e : f i x = y
    · exact Or.inr e
    exact Or.inl (Finset.mem_filter.mpr ⟨hy,e⟩)
  rw [Finset.not_nonempty_iff_eq_empty.mp ne]
  exact ⟨∅,by simp [Fits]⟩

#print axioms Series.approx
#print axioms Series.accuracy
#print axioms Series.exact

end Resampling

end
end SampleCompression.SeedResearch.Rate
