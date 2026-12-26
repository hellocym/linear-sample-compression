import SampleCompressionExchangeAdd

/-! Ten rows on a pentagon. Each of the five edges and each
complement of a diagonal is a positive set. Every two-coordinate
observation has a second extension. -/
namespace SampleCompression.SeedResearch.Exchange.Pentagon
open scoped Classical

abbrev Point := Fin 5

def row (i : Fin 10) (x : Point) : Bool :=
  Nat.testBit (![3,6,11,12,13,17,21,22,24,26] i : ℕ) x.val

def pent : Set (Point → Bool) := Set.range row

theorem vc : VCAtMost pent 2 := by
  apply Block.Thin.vc
  have check : ∀ x y z : Point, ∃ a b c : Bool,
      ∀ i : Fin 10, (row i x,row i y,row i z) ≠ (a,b,c) := by decide +kernel
  intro x y z
  obtain ⟨a,b,c,h⟩ := check x y z
  refine ⟨a,b,c,?_⟩
  rintro _ ⟨i,rfl⟩
  exact h i

lemma pair : Shatters pent {0,1} := by
  have test : ∀ a b : Bool, ∃ i, row i 0 = a ∧ row i 1 = b := by decide
  intro g
  obtain ⟨i,h0,h1⟩ := test (g 0) (g 1)
  refine ⟨row i,Set.mem_range_self _,?_⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;> assumption

set_option maxHeartbeats 1000000 in
theorem twin : ∀ (i : Fin 10) (x y : Point), ∃ j : Fin 10,
    row j x = row i x ∧ row j y = row i y ∧ ∃ z, row j z ≠ row i z := by decide +kernel

lemma move_of_two {T : Sample Point} (ht : Legal pent 2 T) :
    ∃ z, Move pent (layer pent 2) T z := by
  let _ : DecidableEq Point := fun _ _ => Classical.propDecidable _
  have cd := (dom_card ht.1).trans ht.2
  obtain ⟨x,y,_,eq⟩ := Finset.card_eq_two.mp cd
  obtain ⟨_,⟨i,rfl⟩,fit⟩ := ht.1
  obtain ⟨j,hx,hy,z,diff⟩ := twin i x y
  have same (u) (hu : u ∈ dom T) : row j u = row i u := by
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption
  have fr : Fresh T z := fun b e => diff (same z (Finset.mem_image_of_mem Prod.fst e))
  have fit' : Fits (row j) T := fun u c h =>
    (same u (Finset.mem_image_of_mem Prod.fst h)).trans (fit _ _ h)
  have ex (b : Bool) : ∃ m : Fin 10, Fits (row m) T ∧ row m z = b := by
    by_cases e : row i z = b
    · exact ⟨i,fit,e⟩
    have two : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
    exact ⟨j,fit',two _ _ _ diff e⟩
  refine ⟨z,fr,fun b => ?_⟩
  obtain ⟨m,hm,me⟩ := ex b
  have real : Realizable pent (insert (z,b) T) := by
    refine ⟨row m,Set.mem_range_self _,fun u c hu => ?_⟩
    rcases Finset.mem_insert.mp hu with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact me
    exact hm _ _ e
  exact ⟨real,fun p hp => mem_layer.mpr ⟨below real
    (Finset.insert_subset_insert _ (Finset.erase_subset _ _)),(swap_card fr b hp).trans ht.2⟩⟩

theorem core : Core pent 2 (layer pent 2) := by
  refine ⟨?_,fun _ e => mem_layer.mp e,fun _ e => move_of_two (mem_layer.mp e)⟩
  refine ⟨{(0,true),(1,true)},mem_layer.mpr ⟨⟨row 0,Set.mem_range_self _,?_⟩,by decide⟩⟩
  intro x b h
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem exact_priority : prioritySize pent = 3 := by
  have gt := core.lt_size
  suffices le : prioritySize pent ≤ 3 by omega
  by_contra! lt
  obtain ⟨F,h⟩ := below_size lt
  obtain ⟨T,ht⟩ := h.nonempty
  have tree := h.branch (by decide) ht (Finset.empty_subset _)
    (show 4+(∅ : Sample Point).card ≤ 3+1 by simp)
  have lim := tree.count row Finset.univ (by
    rintro f ⟨⟨i,rfl⟩,_⟩
    exact ⟨i,Finset.mem_univ _,rfl⟩)
  simp at lim

#print axioms vc
#print axioms pair
#print axioms exact_priority

end SampleCompression.SeedResearch.Exchange.Pentagon
