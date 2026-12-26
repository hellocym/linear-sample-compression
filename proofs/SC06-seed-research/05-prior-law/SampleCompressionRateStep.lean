import SampleCompressionRateCorner

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

variable {I V : Type} [Fintype I] [Fintype V] {r : I → V → ℕ} {s : Finset V}
  {f : I → V} {i : I} {y : V}

def nextPoints (r : I → V → ℕ) (s : Finset V) :=
  Finset.univ.filter fun y => y ∉ s ∧ Face r (insert y s)

omit [Fintype I] [Fintype V] in
lemma Opens.maximal (op : Opens r s i y) (hs : Face r s) :
    Face r (insert y s) ↔ ∀ z, Opens r s i z → r i z ≤ r i y := by
  constructor
  · intro hf z hz
    obtain ⟨j,hj⟩ := hf z
    by_cases e : j = i
    · subst j
      exact hj _ (Finset.mem_insert_self _ _)
    obtain ⟨x,hx,lt⟩ := hz j e
    exact False.elim (lt.not_ge (hj x (Finset.mem_insert_of_mem hx)))
  · intro mx z
    by_cases o : Opens r s i z
    · refine ⟨i,fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with e | e
      · subst x; exact mx z o
      exact o.below hs x e
    unfold Opens at o
    push Not at o
    obtain ⟨j,ne,le⟩ := o
    obtain ⟨u,hu,lt⟩ := op j ne
    refine ⟨j,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with e | e
    · subst x; exact (le u hu).trans lt.le
    exact le x e

lemma Minima.extension (h : Minima r s f) (inj : ∀ i, Function.Injective (r i))
    (card : s.card + 1 = Fintype.card I) (hy : y ∈ nextPoints r s) :
    ∃ i ∈ twice Finset.univ f, Opens r s i y := by
  obtain ⟨out,face⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨g,hg⟩ := minima_exists r (Finset.insert_nonempty y s)
  have full := hg.unique inj face (by rw [Finset.card_insert_of_notMem out,card])
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp
    (show y ∈ Finset.univ.image g by rw [hg.onto inj face]; exact Finset.mem_insert_self _ _)
  have op : Opens r s i y := by
    intro j ne
    have ng : g j ≠ y := fun e => ne (full (e.trans eq.symm))
    exact ⟨g j,(Finset.mem_insert.mp (hg j).1).resolve_left ng,
      lt_of_le_of_ne ((hg j).2 y (Finset.mem_insert_self _ _)) (fun e => ng (inj j e))⟩
  have hs := face.sub (Finset.subset_insert y s)
  refine ⟨i,(redundant (Finset.mem_univ _)).mpr ?_,op⟩
  rw [h.onto inj hs]
  refine Finset.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (h j).1
  intro x hx
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp
    (show x ∈ Finset.univ.image g by rw [hg.onto inj face]; exact Finset.mem_insert_of_mem hx)
  have ji : j ≠ i := by rintro rfl; exact out ((he.symm.trans eq) ▸ hx)
  exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨ji,Finset.mem_univ _⟩,
    inj j (le_antisymm ((h j).2 _ hx)
      (he ▸ (hg j).2 (f j) (Finset.mem_insert_of_mem (h j).1)))⟩

#print axioms Minima.extension

end Corner

end
end SampleCompression.SeedResearch.Rate
