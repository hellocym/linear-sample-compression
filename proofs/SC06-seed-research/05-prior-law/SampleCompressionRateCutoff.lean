import SampleCompressionRateRange

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {r N M : ℕ}

lemma atom_hit {f : X → Bool} {S : Sample X} (h : Fits f S) :
    (point f).hit S = 1 := by
  unfold Law.hit
  rw [Finset.sum_eq_single f]
  · simp [point,h]
  · intro g _ ne
    simp [point,ne]
  · simp

theorem small_population (hn : 0 < N) (hh : Fintype.card H ≤ N^r) (M : ℕ) :
    ShortCover H (N:ℝ)⁻¹ r M := by
  let z := (N:ℝ)⁻¹
  have hz : 0 ≤ z := by unfold z; positivity
  have sum : (∑ _ : H, z^r) ≤ 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold z
    rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
    exact_mod_cast hh
  let q := blend Finset.univ (fun _ : H => z^r) (fun _ => by positivity) sum
    (fun f => point f.val) (point (fun _ => false))
  refine ⟨fun _ => q,?_⟩
  rintro S ⟨g,hg,fit⟩ _
  have one : z^r ≤ q.hit S := by
    unfold q
    apply le_trans _ (blend_hit _ _ _ _ _ _ _)
    apply le_trans _ (Finset.single_le_sum (f := fun f : H => z^r*(point f.val).hit S)
      (fun _ _ => mul_nonneg (by positivity) (Law.hit_pos _ _)) (Finset.mem_univ ⟨g,hg⟩))
    simpa only [atom_hit fit,mul_one] using (le_refl (z^r))
  apply le_trans _ (Finset.single_le_sum (f := fun T : Sample X => z^T.card*q.hit S)
    (fun _ _ => mul_nonneg (by positivity) (Law.hit_pos _ _)) (Finset.empty_mem_powerset S))
  simpa [z] using one

#print axioms small_population

end
end SampleCompression.SeedResearch.Rate
