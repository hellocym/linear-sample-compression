import SampleCompressionExchangeEdges

/-! Pick a fixed number of labeled points whose inputs
maximize the number of attainable old labelings in the family. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {k t d : ℕ} {F : Finset (Sample X)}
variable {A T : Sample X}

noncomputable def dom (T : Sample X) : Finset X := T.image Prod.fst

lemma dom_card (hr : Realizable H T) : (dom T).card = T.card :=
  Finset.card_image_of_injOn (fun _ hp _ hq he => unique hr hp hq he)

def Peak (H : Set (X → Bool)) (F : Finset (Sample X)) (A : Sample X) :=
  ∀ V ∈ F, ∀ D ⊆ dom V, D.card = A.card → tr H D ≤ tr H (dom A)

lemma dom_sub (h : A ⊆ T) : dom A ⊆ dom T := Finset.image_mono Prod.fst h

lemma peak (h : Core H k F) (ht : t ≤ k) :
    ∃ V ∈ F, ∃ A ⊆ V, A.card = t ∧ Peak H F A := by
  let D := F.biUnion fun V => (dom V).powersetCard t
  obtain ⟨U,hu⟩ := h.nonempty
  have e := (dom_card (h.legal U hu).1).trans (h.legal U hu).2
  obtain ⟨W,hw,hc⟩ := Finset.exists_subset_card_eq (show t ≤ (dom U).card by omega)
  have nd : D.Nonempty :=
    ⟨W,Finset.mem_biUnion.mpr ⟨U,hu,Finset.mem_powersetCard.mpr ⟨hw,hc⟩⟩⟩
  obtain ⟨B,hb,hm⟩ := Finset.exists_max_image D (tr H) nd
  obtain ⟨V,hv,hb⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨bs,bc⟩ := Finset.mem_powersetCard.mp hb
  let A := V.filter (fun p => p.1 ∈ B)
  have av : A ⊆ V := Finset.filter_subset _ _
  have ha : dom A = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2
    intro hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (bs hx)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hx⟩,rfl⟩
  have ac := (dom_card (below (h.legal V hv).1 av)).symm.trans
    ((congrArg Finset.card ha).trans bc)
  refine ⟨V,hv,A,av,ac,fun Z hz R hr he => ?_⟩
  rw [ha]
  exact hm _ (Finset.mem_biUnion.mpr
    ⟨Z,hz,Finset.mem_powersetCard.mpr ⟨hr,he.trans ac⟩⟩)

lemma disjoint_residual (h : Core H k F) (ht : T ∈ residual F A) :
    Disjoint (dom A) (dom T) := by
  obtain ⟨V,hv,ha,rfl⟩ := mem_residual.mp ht
  apply Finset.disjoint_left.mpr
  intro x hx he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp he
  obtain ⟨hq,out⟩ := Finset.mem_sdiff.mp hq
  exact out ((unique (h.legal _ hv).1 hq (ha hp) eq).symm ▸ hp)

theorem peak_split (h : Core H k F) (hd : VCAtMost H d) (hm : Peak H F A)
    (ht : T ∈ residual F A) {p : X × Bool} (hp : p ∈ T) :
    (A.card+1-d)*tr (either H (dom A) p.1) (dom A) ≤ d*tr H (dom A) := by
  have out : p.1 ∉ dom A := fun hx => Finset.disjoint_left.mp (disjoint_residual h ht)
    hx (Finset.mem_image_of_mem Prod.fst hp)
  obtain ⟨V,hv,ha,rfl⟩ := mem_residual.mp ht
  have hc := dom_card (below (h.legal _ hv).1 ha)
  rw [← hc]
  apply split_bound hd out
  intro y hy
  refine hm V hv _ (Finset.insert_subset
    (Finset.mem_image_of_mem Prod.fst (Finset.mem_sdiff.mp hp).1)
    ((Finset.erase_subset _ _).trans (dom_sub ha))) ?_
  rw [Finset.card_insert_of_notMem (fun e => out (Finset.mem_of_mem_erase e)),
    Finset.card_erase_add_one hy,hc]

#print axioms peak_split

end SampleCompression.SeedResearch.Exchange
