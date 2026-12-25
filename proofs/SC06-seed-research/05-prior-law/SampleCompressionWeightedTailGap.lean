import SampleCompressionPriorTail

/-! Weighted tail tests are strictly stronger than uniform-subset tests.
Nine coordinates and fourteen candidate error sets yield a finite
VC<=2 counterexample at error threshold 1/8. -/
namespace SampleCompression.SeedResearch

def uniformTailErrorRows : Finset (Finset (Fin 9)) :=
  {{0},{1},{2},{3},{4,5},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8},{7,8}}

def tailWeightUnits (x : Fin 9) : ℕ := if x.val<4 then 65 else 48

def weightedErrorUnits (E : Finset (Fin 9)) : ℕ := ∑ x∈E,tailWeightUnits x

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
/-- Every uniform subset has a row in its 1/8 error tail. This is an
exhaustive finite kernel check of all 512 subsets. -/
theorem uniform_subsets_have_tail :
    ∀ T : Finset (Fin 9),∃ E∈uniformTailErrorRows,8*(T∩E).card≤T.card := by
  decide

theorem tail_weights_total : (∑ x : Fin 9,tailWeightUnits x)=500 := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
/-- The one nonuniform rational distribution has empty candidate tail.
The weight vector is (65,65,65,65,48,48,48,48,48)/500. -/
theorem nonuniform_tail_empty :
    ∀ E∈uniformTailErrorRows,500<8*weightedErrorUnits E := by
  decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem uniformTail_rows_card :
    ∀ E∈uniformTailErrorRows,E.card≤2 := by decide

def UniformTailClass : Set (Fin 9→Bool) :=
  Set.range (fun E : ↑(insert (∅ : Finset (Fin 9)) uniformTailErrorRows) =>
    fun x => !(decide (x∈E.val)))

/-- The perfect row can be added to the ambient class without raising its
VC dimension above two. Thus the all-positive sample is realizable. -/
theorem uniform_tail_class_vc : VCAtMost UniformTailClass 2 := by
  classical
  intro A hA
  obtain ⟨g,⟨E,rfl⟩,hfit⟩ := hA (fun _ => false)
  have hsub : A⊆E.val := by
    intro x hx
    have hh := hfit x hx
    simpa using hh
  have hc : E.val.card≤2 := by
    rcases Finset.mem_insert.mp E.property with he | he
    · simp [he]
    · exact uniformTail_rows_card E.val he
  exact (Finset.card_le_card hsub).trans hc

theorem uniform_tail_perfect : (fun _ : Fin 9 => true)∈UniformTailClass := by
  refine ⟨⟨∅,Finset.mem_insert_self _ _⟩,?_⟩
  funext x
  simp

#print axioms uniform_subsets_have_tail
#print axioms nonuniform_tail_empty
#print axioms uniform_tail_class_vc
end SampleCompression.SeedResearch
