import SampleCompressionRateTrainingSet

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {X A : Type} [Fintype A] [Nonempty A]

/-- Convert a successful multiset of n draws into a subset of size at
most 15n+3, preserving all successes simultaneously. -/
theorem erase_counts (g : (A → X × Bool) → X → Bool) (h : SymmetricRule g) :
    ∃ R : Sample X → X → Bool, ∀ S : Sample X, (∃ f, Fits f S) →
      ∀ u : A → X × Bool, (∀ i, u i ∈ S) →
      ∃ U : Sample X, U ⊆ S ∧ U.card ≤ 15*Fintype.card A+3 ∧
        ∀ x ∈ S, g u x.1 = x.2 → R U x.1 = x.2 := by
  choose D ok using menu g h
  have cap : Fintype.card (Tags A) ≤ 2^(2*Fintype.card A) := (Fintype.card_fin _).le
  obtain ⟨R,dec⟩ := keep_correct (k := Fintype.card A) cap
    (by have := Fintype.card_pos (α := A); omega) D
  refine ⟨R,fun S hs u valid => ?_⟩
  let T := Finset.univ.image u
  have size : T.card ≤ Fintype.card A := Finset.card_image_le.trans (Finset.card_univ.le)
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact valid i
  obtain ⟨j,eq⟩ := ok T u (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) size
  obtain ⟨U,us,sz,keep⟩ := dec S hs T sub size j
  rw [eq] at keep
  exact ⟨U,us,by omega,keep⟩

#print axioms erase_counts

end Resampling

end
end SampleCompression.SeedResearch.Rate
