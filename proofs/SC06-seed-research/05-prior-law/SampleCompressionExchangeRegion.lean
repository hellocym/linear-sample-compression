import SampleCompressionExchangeChain

/-! A region in which fixing a short disjoint sample changes
the fraction of ambiguous old traces from small to more than half. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

def zone (H : Set (X → Bool)) (d : ℕ) (D : Finset X) (B : Sample X) : Set X :=
  {x | x ∉ D ∧ x ∉ dom B ∧
    (D.card+1-d)*tr (either H D x) D ≤ d * tr H D ∧
    tr (version H B) D < 2 * tr (either (version H B) D x) D}

lemma available (h : Core H k F) (hv : V ∈ F)
    (room : A.card + B.card < k) :
    ∃ p ∈ V, p ∉ A ∧ p ∉ B := by
  by_contra! hh
  have le : V ⊆ A ∪ B := fun p hp => Finset.mem_union.mpr (or_iff_not_imp_left.mpr (hh p hp))
  have bad := (Finset.card_le_card le).trans (Finset.card_union_le _ _)
  rw [(h.legal _ hv).2] at bad
  omega

lemma fresh_out (hx : Fresh V x) (ha : A ⊆ V) : x ∉ dom A := by
  intro e
  obtain ⟨⟨y,b⟩,hy,eq⟩ := Finset.mem_image.mp e
  change y = x at eq
  subst y
  exact hx b (ha hy)

lemma inside (h : Core H k F) (hd : VCAtMost H d)
    (hm : Peak H F A) (ret : Retains H F A B) (room : A.card + B.card < k)
    (hv : V ∈ F) (av : A ⊆ V) (bv : B ⊆ V) (mv : Move H F V x) :
    x ∈ zone H d (dom A) B := by
  obtain ⟨p,hp,pa,pb⟩ := available h hv room
  have xa := fresh_out mv.1 av
  have xb := fresh_out mv.1 bv
  have a (b) : A ⊆ swapIn V p x b :=
    fun _ e => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun eq => pa (eq ▸ e),av e⟩)
  have b' (b) : B ⊆ swapIn V p x b :=
    fun _ e => Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun eq => pb (eq ▸ e),bv e⟩)
  have m (b) := (mv.2 b).2 p hp
  have na (b) : (x,b) ∉ A := fun e => mv.1 b (av e)
  have nb (b) : (x,b) ∉ B := fun e => mv.1 b (bv e)
  refine ⟨xa,xb,?_,?_⟩
  · have hr : swapIn V p x false \ A ∈ residual F A :=
      mem_residual.mpr ⟨_,m false,a false,rfl⟩
    rw [dom_card (below (h.legal _ hv).1 av)]
    exact peak_split h hd hm hr (p := (x,false))
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,na false⟩)
  have le (b) := ret _ (m b) (a b) (b' b) (x,b)
    (Finset.mem_insert_self _ _) (na b) (nb b)
  have he := branches (version H B) (dom A) x
  rw [← version_insert,← version_insert] at he
  have h0 := le false
  have h1 := le true
  omega

def MovesIn (H : Set (X → Bool)) (F : Finset (Sample X)) (Z : Set X) :=
  ∀ V ∈ F, ∃ x ∈ Z, Move H F V x

theorem localize (h : Core H k F) (hd : VCAtMost H d) (ht : 0 < t) (hk : 4*t ≤ k) :
    ∃ A B : Sample X, A.card = t ∧ B.card < 3*t ∧ Disjoint (dom A) (dom B) ∧
      Realizable H (A ∪ B) ∧ ∃ G, Core (version H (A ∪ B)) (k-(A ∪ B).card) G ∧
        MovesIn (version H (A ∪ B)) G (zone H d (dom A) B) := by
  obtain ⟨V,hv,A,av,ac,hm⟩ := peak h (show t ≤ k by omega)
  obtain ⟨W,hw,aw,B,bw,ds,bc,ret⟩ := stable h hv av (by omega)
  have sub := Finset.union_subset aw bw
  have dd : Disjoint (dom A) (dom B) := by
    have e : W \ A ∈ residual F A := mem_residual.mpr ⟨_,hw,aw,rfl⟩
    apply Disjoint.mono_right _ (disjoint_residual h e)
    exact dom_sub (fun _ hb => Finset.mem_sdiff.mpr
      ⟨bw hb,fun ha => Finset.disjoint_left.mp ds ha hb⟩)
  let C := A ∪ B
  have mv : MovesIn (version H C) (residual F C) (zone H d (dom A) B) := by
    intro T ht'
    obtain ⟨U,hu,cu,rfl⟩ := mem_residual.mp ht'
    obtain ⟨au,bu⟩ := Finset.union_subset_iff.mp cu
    obtain ⟨x,hx⟩ := h.move U hu
    refine ⟨x,inside h hd hm ret (by omega) hu au bu hx,?_⟩
    obtain ⟨hx,ms⟩ := hx
    refine ⟨fun b e => hx b (Finset.mem_sdiff.mp e).1,fun b => ?_⟩
    obtain ⟨⟨g,hg,fit⟩,next⟩ := ms b
    refine ⟨⟨g,⟨hg,fun _ _ e => fit _ _ (Finset.mem_insert_of_mem (cu e))⟩,?_⟩,?_⟩
    · exact fun _ _ e => fit _ _ (Finset.insert_subset_insert _ Finset.sdiff_subset e)
    intro p hp
    obtain ⟨hp,out⟩ := Finset.mem_sdiff.mp hp
    refine mem_residual.mpr ⟨_,next _ hp,?_,?_⟩
    · intro q hq
      have ne : q ≠ p := by rintro rfl; contradiction
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,cu hq⟩)
    ext q
    by_cases he : q = (x,b)
    · have n : (x,b) ∉ C := fun he => hx b (cu he)
      simp [he,swapIn,n]
    simp [swapIn,he,and_assoc]
  refine ⟨A,B,ac,by omega,dd,below (h.legal _ hw).1 sub,_,reply_core h hw sub ?_,mv⟩
  intro U hu cu
  obtain ⟨x,_,hx⟩ := mv _ (mem_residual.mpr ⟨_,hu,cu,rfl⟩)
  exact ⟨x,hx⟩

#print axioms localize

end SampleCompression.SeedResearch.Exchange
