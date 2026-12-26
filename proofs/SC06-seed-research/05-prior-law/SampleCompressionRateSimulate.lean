import SampleCompressionRateSchedule

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {X : Type}

/-- The output rule does not depend on the budget k. -/
theorem simulate (D : Stages X) :
    ∃ R : Sample X → X → Bool, ∀ k, ∀ S T : Sample X, T ⊆ S → T.card ≤ k →
      ∀ j : TwoKeys.Msg (2*k), Fits (D k T j) S →
        ∃ U : Sample X, U ⊆ S ∧ U.card ≤ 16*k+2 ∧ Fits (R U) S := by
  let _ : LinearOrder X := WellOrderingRel.isWellOrder.linearOrder
  refine ⟨fun U => master D (TwoKeys.order U),fun k S T sub sz j fit => ?_⟩
  have h : TwoKeys.Correct (D k T j) S := fun x hx => fit _ _ hx
  have hs := TwoKeys.sortedOfFits h
  have ok : TwoKeys.Fits (D k (TwoKeys.order T).toFinset j) (TwoKeys.order S) := by
    rw [TwoKeys.orderedSet]
    exact TwoKeys.asList.mp (by simpa only [TwoKeys.orderedSet] using h)
  obtain ⟨v,hv,len,out⟩ := route_hit D k _ _ j hs (TwoKeys.orderedSub sub)
    (by simpa only [TwoKeys.orderedLen] using sz) ok
  have he := TwoKeys.reOrder hv
  refine ⟨v.toFinset,?_,?_,?_⟩
  · intro y hy
    exact TwoKeys.orderedMem.mp (hv.subset (List.mem_toFinset.mp hy))
  · have eq := congrArg List.length he
    rw [TwoKeys.orderedLen] at eq
    exact eq.le.trans len
  · intro x b hb
    change master D (TwoKeys.order v.toFinset) x = b
    rw [he]
    exact out (x,b) (TwoKeys.orderedMem.mpr hb)

#print axioms simulate

end Resampling

end
end SampleCompression.SeedResearch.Rate
