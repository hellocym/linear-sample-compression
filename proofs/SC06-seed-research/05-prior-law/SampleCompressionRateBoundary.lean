import SampleCompressionRateNeighbor

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

variable {I V : Type} [Fintype I] [Fintype V] {r : I → V → ℕ}
  {c : V → I} {d : I → V} {s : Finset V} {a : I}

structure Frame (r : I → V → ℕ) (c : V → I) (d : I → V) : Prop where
  inj : ∀ i, Function.Injective (r i)
  tag : ∀ i, c (d i) = i
  low : ∀ i v, v ≠ d i → r i (d i) < r i v
  high : ∀ i j, i ≠ j → ∀ v, v ∉ Set.range d → r i v < r i (d j)
  real : ∃ v, v ∉ Set.range d

omit [Fintype I] [Fintype V] in
lemma Frame.real_vertex (h : Frame r c d) (hs : Face r s) :
    ¬ (∀ i, d i ∈ s) := by
  obtain ⟨v,hv⟩ := h.real
  obtain ⟨i,hi⟩ := hs v
  exact fun all => (h.low i v (fun e => hv ⟨i,e.symm⟩)).not_ge (hi _ (all i))

def rim (d : I → V) (a : I) := (Finset.univ.erase a).image d

omit [Fintype V] in
lemma Frame.rim_color (h : Frame r c d) (a : I) :
    (rim d a).image c = Finset.univ.erase a := by
  simp [rim,Finset.image_image,Function.comp_def,h.tag]

omit [Fintype V] in
lemma Frame.rim_card (h : Frame r c d) (a : I) :
    (rim d a).card + 1 = Fintype.card I := by
  have di : Function.Injective d := Function.LeftInverse.injective h.tag
  rw [rim,Finset.card_image_of_injective _ di,
    Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ]

lemma Frame.boundary (h : Frame r c d) (a : I) :
    Face r (rim d a) ∧ (nextPoints r (rim d a)).card = 1 := by
  let B := Finset.univ.filter fun v => v ∉ Set.range d
  have ne : B.Nonempty := by
    obtain ⟨v,hv⟩ := h.real
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨y,hy,mx⟩ := Finset.exists_max_image B (r a) ne
  have yr : y ∉ Set.range d := (Finset.mem_filter.mp hy).2
  have lt (x : V) (hx : x ∈ rim d a) : r a y < r a x := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact h.high a j (Finset.mem_erase.mp hj).1.symm y yr
  have ext : Face r (insert y (rim d a)) := by
    intro z
    by_cases zr : z ∈ Set.range d
    · obtain ⟨j,rfl⟩ := zr
      exact ⟨j,fun x _ => by
        by_cases eq : x = d j
        · rw [eq]
        exact (h.low j x eq).le⟩
    refine ⟨a,fun x hx => ?_⟩
    have le := mx z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zr⟩)
    rcases Finset.mem_insert.mp hx with e | e
    · subst x; exact le
    exact le.trans (lt x e).le
  have mem (j : I) (hj : j ≠ a) : d j ∈ rim d a :=
    Finset.mem_image_of_mem d (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  refine ⟨ext.sub (Finset.subset_insert _ _),Finset.card_eq_one.mpr ⟨y,?_⟩⟩
  ext v
  rw [nextPoints,Finset.mem_filter,Finset.mem_singleton,and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨out,hf⟩
    have vr : v ∉ Set.range d := by
      rintro ⟨i,rfl⟩
      by_cases eq : i = a
      · subst i
        exact h.real_vertex hf (fun j => by
          by_cases e : j = a
          · rw [e]; exact Finset.mem_insert_self _ _
          exact Finset.mem_insert_of_mem (mem _ e))
      exact out (mem i eq)
    obtain ⟨i,hi⟩ := hf y
    have ia : i = a := by
      by_contra bad
      exact (h.low i y (fun eq => yr ⟨i,eq.symm⟩)).not_ge
        (hi _ (Finset.mem_insert_of_mem (mem _ bad)))
    subst i
    exact h.inj a (le_antisymm (mx v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vr⟩))
      (hi _ (Finset.mem_insert_self _ _)))
  · rintro rfl
    exact ⟨fun hx => (lt _ hx).ne rfl,ext⟩

#print axioms Frame.boundary

end Corner

end
end SampleCompression.SeedResearch.Rate
