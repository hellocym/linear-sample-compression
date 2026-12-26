import SampleCompressionRateBoundary

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

variable {I V : Type} [Fintype I] [Fintype V] {r : I → V → ℕ}
  {c : V → I} {d : I → V} {s : Finset V} {a : I}

def panel (r : I → V → ℕ) (c : V → I) (a : I) (s : Finset V) :=
  Face r s ∧ s.card+1 = Fintype.card I ∧ s.image c = Finset.univ.erase a

def top (r : I → V → ℕ) (c : V → I) (a : I) (s : Finset V) :=
  Face r s ∧ s.card = Fintype.card I ∧ s.image c = Finset.univ.erase a

lemma Frame.panel_count (h : Frame r c d) (hc : panel r c a s) (ne : s ≠ rim d a) :
    (nextPoints r s).card = 2 := by
  have ex : ∃ v ∈ s, v ∉ Set.range d := by
    by_contra! bad
    apply ne
    refine Finset.eq_of_subset_of_card_le ?_ (by have := h.rim_card a; have := hc.2.1; omega)
    intro v hv
    obtain ⟨j,rfl⟩ := bad v hv
    have ca := Finset.mem_image_of_mem c hv
    rw [hc.2.2,h.tag] at ca
    exact Finset.mem_image_of_mem d ca
  obtain ⟨v,hv,real⟩ := ex
  obtain ⟨f,hf⟩ := minima_exists r (show s.Nonempty from ⟨v,hv⟩)
  apply two_neighbors hf hc.1 h.inj hc.2.1
  intro i _
  exact ⟨d i,fun j ji => ⟨v,hv,h.high j i ji v real⟩⟩

def Rainbow (r : I → V → ℕ) (c : V → I) :=
  ∃ s : Finset V, Face r s ∧ s.card = Fintype.card I ∧ s.image c = Finset.univ

omit [Fintype V] in
lemma no_rainbow (bad : ¬ Rainbow r c) (a : I) (s : Finset V) (y : V) :
    (panel r c a s ∧ y ∉ s ∧ Face r (insert y s)) ↔
    (top r c a (insert y s) ∧ y ∈ twice (insert y s) c ∧ y ∉ s) := by
  have m := Finset.mem_insert_self y s
  constructor
  · rintro ⟨⟨_,sz,tag⟩,out,hf⟩
    have sz' : (insert y s).card = Fintype.card I := by rw [Finset.card_insert_of_notMem out,sz]
    have ne : c y ≠ a := by
      intro e
      exact bad ⟨_,hf,sz',by rw [Finset.image_insert,tag,e,Finset.insert_erase (Finset.mem_univ _)]⟩
    have eq : (insert y s).image c = Finset.univ.erase a := by
      rw [Finset.image_insert,tag,Finset.insert_eq_of_mem
        (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)]
    exact ⟨⟨hf,sz',eq⟩,(redundant m).mpr (by rw [Finset.erase_insert out,tag,eq]),out⟩
  · rintro ⟨⟨hf,sz,tag⟩,tw,out⟩
    rw [Finset.card_insert_of_notMem out] at sz
    have e := (redundant m).mp tw
    rw [Finset.erase_insert out,tag] at e
    exact ⟨⟨hf.sub (Finset.subset_insert _ _),sz,e⟩,out,hf⟩

#print axioms Frame.panel_count
#print axioms no_rainbow

end Corner

end
end SampleCompression.SeedResearch.Rate
