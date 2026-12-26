import SampleCompressionExchangeWitness

/-! Counting exactly the old traces that allow both answers at x. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {D U : Finset X} {H J : Set (X → Bool)} {x : X}

def either (H : Set (X → Bool)) (D : Finset X) (x : X) :=
  {g | g ∈ H ∧ ∀ b : Bool, ∃ h ∈ H, h x = b ∧ label D h = label D g}

noncomputable def tr (H : Set (X → Bool)) (D : Finset X) :=
  (patterns D H).card

lemma realizes : U ∈ patterns D H ↔ ∃ g ∈ H, label D g = U := by
  refine ⟨fun hu => (Finset.mem_filter.mp hu).2,?_⟩
  rintro ⟨_,hg,rfl⟩
  exact mem_patterns _ hg

lemma tr_mono (D : Finset X) (h : H ⊆ J) : tr H D ≤ tr J D := by
  apply Finset.card_le_card
  intro U hu
  obtain ⟨g,hg,rfl⟩ := realizes.mp hu
  exact mem_patterns _ (h hg)

lemma either_mono (H : Set (X → Bool)) (x : X) (hu : U ⊆ D) :
    either H D x ⊆ either H U x := by
  rintro g ⟨hg,h⟩
  refine ⟨hg,fun b => ?_⟩
  obtain ⟨f,hf,hb,eq⟩ := h b
  exact ⟨f,hf,hb,label_eq.mpr fun y hy => label_eq.mp eq y (hu hy)⟩

lemma tr_step (H : Set (X → Bool)) (hx : x ∉ D) :
    tr H (insert x D) = tr H D + tr (either H D x) D := by
  let F (b : Bool) := patterns D {g | g ∈ H ∧ g x = b}
  have un : F false ∪ F true = patterns D H := by
    ext U
    simp only [F,Finset.mem_union,realizes,Set.mem_ofPred_eq]
    constructor
    · rintro (⟨g,⟨hg,_⟩,rfl⟩ | ⟨g,⟨hg,_⟩,rfl⟩) <;> exact ⟨g,hg,rfl⟩
    rintro ⟨g,hg,rfl⟩
    cases h : g x
    · exact Or.inl ⟨g,⟨hg,h⟩,rfl⟩
    exact Or.inr ⟨g,⟨hg,h⟩,rfl⟩
  have inter : F false ∩ F true = patterns D (either H D x) := by
    ext U
    simp only [F,Finset.mem_inter,realizes,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨f,⟨hf,h0⟩,rfl⟩,⟨g,⟨hg,h1⟩,eq⟩⟩
      refine ⟨f,⟨hf,fun b => ?_⟩,rfl⟩
      cases b
      · exact ⟨f,hf,h0,rfl⟩
      exact ⟨g,hg,h1,eq⟩
    rintro ⟨g,⟨_,h⟩,rfl⟩
    obtain ⟨f,hf,h0,e0⟩ := h false
    obtain ⟨u,hu,h1,e1⟩ := h true
    exact ⟨⟨f,⟨hf,h0⟩,e0⟩,⟨u,⟨hu,h1⟩,e1⟩⟩
  have ne (b) (U) (h : U ∈ F b) : x ∉ U := fun hu => hx (sub_patterns h hu)
  have eq : patterns (insert x D) H = F false ∪ (F true).image (insert x) := by
    ext U
    simp only [F,realizes,Finset.mem_union,Finset.mem_image,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g,hg,rfl⟩
      cases e : g x
      · exact Or.inl ⟨g,⟨hg,e⟩,by simp [label,Finset.filter_insert,e]⟩
      exact Or.inr ⟨_,⟨g,⟨hg,e⟩,rfl⟩,by simp [label,Finset.filter_insert,e]⟩
    rintro (⟨g,⟨hg,e⟩,rfl⟩ | ⟨_,⟨g,⟨hg,e⟩,rfl⟩,rfl⟩) <;>
      exact ⟨g,hg,by simp [label,Finset.filter_insert,e]⟩
  have dis : Disjoint (F false) ((F true).image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro U hu he
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp he
    exact ne _ _ hu (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (↑(F true) : Set (Finset X)) := by
    intro U hu V hv he
    simpa only [Finset.erase_insert (ne _ _ hu),Finset.erase_insert (ne _ _ hv)] using
      congrArg (fun W : Finset X => W.erase x) he
  rw [tr,eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj,
    ← Finset.card_union_add_card_inter,un,inter]
  rfl

#print axioms tr_step

end SampleCompression.SeedResearch.Exchange
