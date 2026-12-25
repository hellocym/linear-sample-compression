import SampleCompressionPriorityGap
namespace SampleCompression.SeedResearch.SmallObstruction
/-- A genuine shattered pair, so this is exactly a VC-dimension-two class. -/
theorem hardClass_shatters_pair : Shatters hardClass ({0,1} : Finset (Fin 4)) := by
  classical
  intro b
  have hrow (i : Fin 6) (h0 : hardRow i 0 = b 0) (h1 : hardRow i 1 = b 1) :
      ∃ g ∈ hardClass, ∀ x ∈ ({0,1} : Finset (Fin 4)), g x = b x := by
    refine ⟨hardRow i,⟨i,rfl⟩,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0
    · rwa [Finset.mem_singleton.mp hx]
  cases h0 : b 0 <;> cases h1 : b 1
  · exact hrow 1 (h0.symm ▸ (by decide : hardRow 1 0 = false))
      (h1.symm ▸ (by decide : hardRow 1 1 = false))
  · exact hrow 3 (h0.symm ▸ (by decide : hardRow 3 0 = false))
      (h1.symm ▸ (by decide : hardRow 3 1 = true))
  · exact hrow 2 (h0.symm ▸ (by decide : hardRow 2 0 = true))
      (h1.symm ▸ (by decide : hardRow 2 1 = false))
  · exact hrow 0 (h0.symm ▸ (by decide : hardRow 0 0 = true))
      (h1.symm ▸ (by decide : hardRow 0 1 = true))

/-- Adaptive per-key trace representatives have optimal budget two for
this class; every globally ranked trace system fails at that same budget. -/
theorem hardClass_exact_selectable_gap :
    VCAtMost hardClass 2 ∧ Shatters hardClass ({0,1} : Finset (Fin 4)) ∧
    ¬ SelectableWeakTrace hardClass 1 ∧ SelectableWeakTrace hardClass 2 :=
  ⟨hardClass_vc_two,hardClass_shatters_pair,hardClass_no_one_seed,hardClass_has_two_seed⟩

#print axioms hardClass_exact_selectable_gap


end SampleCompression.SeedResearch.SmallObstruction

