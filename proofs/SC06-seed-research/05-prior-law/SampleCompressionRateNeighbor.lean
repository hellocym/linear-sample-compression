import SampleCompressionRateStep

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

variable {I V : Type} [Fintype I] [Fintype V] {r : I → V → ℕ} {s : Finset V}
  {f : I → V} {i : I}

lemma Minima.neighbor (h : Minima r s f) (inj : ∀ i, Function.Injective (r i)) (hs : Face r s)
    (hi : i ∈ twice Finset.univ f) (ex : ∃ v, Opens r s i v) :
    ∃ y ∈ nextPoints r s, Opens r s i y := by
  let b := Finset.univ.filter (Opens r s i)
  have ne : b.Nonempty := by
    obtain ⟨v,hv⟩ := ex
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨y,hy,mx⟩ := Finset.exists_max_image b (r i) ne
  have op := (Finset.mem_filter.mp hy).2
  have hf : Face r (insert y s) := (op.maximal hs).mpr
    (fun v hv => mx v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
  refine ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hf⟩,op⟩
  intro sy
  obtain ⟨_,j,_,ne',eq⟩ := Finset.mem_filter.mp hi
  obtain ⟨u,hu,lt⟩ := op j ne'
  have hy' := op.below hs (f i) (h i).1
  have eq' : f i = y := inj i (le_antisymm ((h i).2 _ sy) hy')
  rw [← eq',eq] at lt
  exact lt.not_ge ((h j).2 _ hu)

theorem two_neighbors (h : Minima r s f) (hs : Face r s)
    (inj : ∀ i, Function.Injective (r i)) (card : s.card+1 = Fintype.card I)
    (avail : ∀ i ∈ twice Finset.univ f, ∃ v, Opens r s i v) :
    (nextPoints r s).card = 2 := by
  have t := two_repeats (h.onto inj hs) (by rw [Finset.card_univ,card])
  have pick := fun i hi => h.neighbor inj hs hi (avail i hi)
  choose g good ok using pick
  rw [← t]
  symm
  refine Finset.card_bij g good ?_ ?_
  · intro i hi j hj eq
    exact (ok i hi).only (eq.symm ▸ ok j hj) hs
  · intro y hy
    obtain ⟨i,hi,op⟩ := h.extension inj card hy
    have a := ((ok i hi).maximal hs).mp (Finset.mem_filter.mp (good i hi)).2.2 y op
    have b := (op.maximal hs).mp (Finset.mem_filter.mp hy).2.2 _ (ok i hi)
    exact ⟨i,hi,inj i (le_antisymm b a)⟩

#print axioms two_neighbors

end Corner

end
end SampleCompression.SeedResearch.Rate
