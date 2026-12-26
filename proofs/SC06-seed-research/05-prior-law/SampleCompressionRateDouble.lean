import SampleCompressionRateConversion

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

/-! A common counting lemma for repeated colors and repeated minima.
Deleting a redundant argument makes an almost bijection bijective. -/
variable {A B : Type} {s : Finset A} {t : Finset B} {f : A → B}

def twice (s : Finset A) (f : A → B) : Finset A :=
  s.filter fun x => ∃ y ∈ s, y ≠ x ∧ f x = f y

lemma redundant {x : A} (hx : x ∈ s) :
    x ∈ twice s f ↔ (s.erase x).image f = s.image f := by
  rw [twice,Finset.mem_filter,and_iff_right hx]
  constructor
  · rintro ⟨y,hy,ne,eq⟩
    refine Finset.Subset.antisymm (Finset.image_mono f (Finset.erase_subset _ _)) ?_
    intro b hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    by_cases h : z = x
    · exact Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨ne,hy⟩,by rw [h,eq]⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h,hz⟩)
  · intro eq
    have m := Finset.mem_image_of_mem f hx
    rw [← eq] at m
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp m
    exact ⟨y,(Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1,he.symm⟩

lemma two_repeats (hf : s.image f = t) (hc : s.card = t.card+1) :
    (twice s f).card = 2 := by
  obtain ⟨x,hx,y,hy,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show t.card < s.card by omega)
    (f := f) (fun a ha => by rw [← hf]; exact Finset.mem_image_of_mem _ ha)
  have tx : x ∈ twice s f := Finset.mem_filter.mpr ⟨hx,y,hy,ne.symm,eq⟩
  have ty : y ∈ twice s f := Finset.mem_filter.mpr ⟨hy,x,hx,ne,eq.symm⟩
  have inj : Set.InjOn f (s.erase x) := by
    apply Finset.card_image_iff.mp
    rw [(redundant hx).mp tx,hf,Finset.card_erase_of_mem hx,hc,Nat.add_sub_cancel]
  have e : twice s f = {x,y} := by
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton]
    refine ⟨fun hz => ?_,fun h => h.elim (fun h => h ▸ tx) (fun h => h ▸ ty)⟩
    by_cases zx : z = x
    · exact Or.inl zx
    obtain ⟨zs,w,ws,wz,e⟩ := Finset.mem_filter.mp hz
    have wx : w = x := by
      by_contra a
      exact wz (inj (Finset.mem_erase.mpr ⟨a,ws⟩) (Finset.mem_erase.mpr ⟨zx,zs⟩) e.symm)
    exact Or.inr (inj (Finset.mem_erase.mpr ⟨zx,zs⟩) (Finset.mem_erase.mpr ⟨ne.symm,hy⟩)
      (by rw [e,wx,eq]))
  simp [e,ne]

#print axioms two_repeats

end Corner

end
end SampleCompression.SeedResearch.Rate
