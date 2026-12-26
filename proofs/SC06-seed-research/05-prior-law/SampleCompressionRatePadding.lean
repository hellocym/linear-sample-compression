import SampleCompressionRateProbability

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! An exact weighted count of all ways of including a designated
set of points in the message. -/
variable {A : Type} {S T : Finset A}

lemma padding_sum (sub : T ⊆ S) (p : ℝ) :
    (∑ U ∈ S.powerset, if T ⊆ U then p^U.card else 0) =
       p^T.card*(1+p)^(S.card-T.card) := by
  rw [← Finset.sum_filter,← Finset.card_sdiff_of_subset sub,← pow_sum,Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun D _ => T ∪ D) (fun U _ => U \ T) ?_ ?_ ?_ ?_ ?_
  · intro D hd
    have h := Finset.mem_powerset.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset sub (h.trans Finset.sdiff_subset)), Finset.subset_union_left⟩
  · intro U hu
    have h := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
    exact Finset.mem_powerset.mpr fun x hx =>
      Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
  · intro D hd
    have h := Finset.mem_powerset.mp hd
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun a => a.1.resolve_left a.2,fun a => ⟨Or.inr a,(Finset.mem_sdiff.mp (h a)).2⟩⟩
  · intro U hu
    have h := (Finset.mem_filter.mp hu).2
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun a => a.elim (fun b => h b) And.left,fun a =>
      or_iff_not_imp_left.mpr (fun b => ⟨a,b⟩)⟩
  · intro D hd
    have ds : Disjoint T D := Finset.disjoint_left.mpr fun x hx dx =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hd dx)).2 hx
    rw [Finset.card_union_of_disjoint ds,pow_add]

#print axioms padding_sum

end
end SampleCompression.SeedResearch.Rate
