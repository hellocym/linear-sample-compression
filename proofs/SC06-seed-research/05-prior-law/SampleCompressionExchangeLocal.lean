import SampleCompressionExchangeRegion

/-! Remove every old point outside the region, then represent the
remaining hypotheses by a single row for each attainable local pattern. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

variable {Z : Set X}

def Over (Z : Set X) (T : Sample X) := ∀ p ∈ T, p.1 ∈ Z

lemma clean (h : Core H k F) (hz : MovesIn H F Z) :
    ∃ G, Core H k G ∧ MovesIn H G Z ∧ ∀ T ∈ G, Over Z T := by
  let G := F.filter (Over Z)
  let bad (T : Sample X) := T.filter (fun p => p.1 ∉ Z)
  have ne : G.Nonempty := by
    obtain ⟨T,ht,hm⟩ := Finset.exists_min_image F (fun W => (bad W).card) h.nonempty
    refine ⟨T,Finset.mem_filter.mpr ⟨ht,?_⟩⟩
    intro p hp
    by_contra out
    obtain ⟨x,hx,_,mv⟩ := hz T ht
    have sub : bad (swapIn T p x false) ⊆ (bad T).erase p := by
      intro q hq
      obtain ⟨hq,qn⟩ := Finset.mem_filter.mp hq
      rcases Finset.mem_insert.mp hq with e|e
      · subst q; exact (qn hx).elim
      obtain ⟨n,qt⟩ := Finset.mem_erase.mp e
      exact Finset.mem_erase.mpr ⟨n,Finset.mem_filter.mpr ⟨qt,qn⟩⟩
    have sm := Finset.card_erase_lt_of_mem (s := bad T) (Finset.mem_filter.mpr ⟨hp,out⟩)
    exact sm.not_ge ((hm _ ((mv false).2 p hp)).trans (Finset.card_le_card sub))
  have mv : MovesIn H G Z := by
    intro V hv
    obtain ⟨hv,good⟩ := Finset.mem_filter.mp hv
    obtain ⟨x,hx,fr,ok⟩ := hz V hv
    refine ⟨x,hx,fr,fun b => ⟨(ok b).1,fun p hp =>
      Finset.mem_filter.mpr ⟨(ok b).2 _ hp,?_⟩⟩⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with e|e
    · exact e.symm ▸ hx
    exact good _ (Finset.mem_of_mem_erase e)
  refine ⟨G,⟨ne,fun T ht => h.legal _ (Finset.mem_filter.mp ht).1,?_⟩,mv,
    fun _ e => (Finset.mem_filter.mp e).2⟩
  intro T ht
  obtain ⟨x,_,hx⟩ := mv T ht
  exact ⟨x,hx⟩

lemma representatives (H : Set (X → Bool)) (D : Finset X) :
    ∃ G : Finset (X → Bool), (↑G : Set (X → Bool)) ⊆ H ∧ G.card ≤ tr H D ∧
      ∀ g ∈ H, ∃ f ∈ G, ∀ x ∈ D, f x = g x := by
  have r : ∀ U : Finset X, ∃ g, U ∈ patterns D H → g ∈ H ∧ label D g = U := by
    intro U
    by_cases hu : U ∈ patterns D H
    · obtain ⟨g,hg,eg⟩ := realizes.mp hu
      exact ⟨g,fun _ => ⟨hg,eg⟩⟩
    exact ⟨fun _ => false,fun e => (hu e).elim⟩
  choose f hf using r
  refine ⟨(patterns D H).image f,?_,Finset.card_image_le,fun g hg => ?_⟩
  · intro g hg
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hg
    exact (hf U hu).1
  have m := mem_patterns D hg
  exact ⟨_,Finset.mem_image_of_mem f m,label_eq.mp (hf _ m).2⟩

theorem local_size [Fintype X] {r L : ℕ} (h : Core H k F) (hz : MovesIn H F Z)
    (hd : VCAtMost H d) (hp : 0 < d) (hs : 32*d*r+6*L ≤ k) :
    2^(r*L) < tr H Z.toFinset := by
  obtain ⟨G,hsb,hn,hg⟩ := representatives H Z.toFinset
  obtain ⟨E,he,eh,good⟩ := clean h hz
  have rep (T : Sample X) (ok : Over Z T) (real : Realizable H T) :
      Realizable (↑G : Set (X → Bool)) T := by
    obtain ⟨g,hg',fit⟩ := real
    obtain ⟨f,hf,agree⟩ := hg _ hg'
    refine ⟨f,hf,fun y b e => ?_⟩
    exact (agree y (Set.mem_toFinset.mpr (ok _ e))).trans (fit _ _ e)
  have hc : Core (↑G : Set (X → Bool)) k E := by
    refine ⟨he.nonempty,fun T ht => ⟨rep T (good _ ht) (he.legal _ ht).1,
      (he.legal _ ht).2⟩,?_⟩
    intro T ht
    obtain ⟨x,hx,fr,mv⟩ := eh T ht
    refine ⟨x,fr,fun b => ⟨rep _ ?_ (mv b).1,(mv b).2⟩⟩
    intro p ep
    rcases Finset.mem_insert.mp ep with e|e
    · exact e.symm ▸ hx
    exact good _ ht _ e
  have vc : VCAtMost (↑G : Set (X → Bool)) d := by
    intro U hu
    apply hd
    intro b
    obtain ⟨g,hg',fit⟩ := hu b
    exact ⟨g,hsb hg',fit⟩
  exact (core_size vc hp hc hs).trans_le hn

#print axioms clean
#print axioms local_size

end SampleCompression.SeedResearch.Exchange
