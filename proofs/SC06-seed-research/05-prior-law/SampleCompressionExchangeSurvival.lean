import SampleCompressionExchangeEmbedding

/-! Minimize the total weight of a group. Every single replacement
contains another entire group, hence has at least the original weight. -/
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

variable [DecidableEq I] [Fintype I] {J : Set (Y → Bool)} {H : Set (X → Bool)}
variable {e : Domain I Y ↪ X}

lemma Shows.extend (h : Shows H (plant I J) e) (hz : zeroRow _ ∈ J)
    (v : Group I) (i₀ : I) (b : Bool) :
    Realizable H (insert (point e (pivot i₀ v),b) (center e v)) := by
  obtain ⟨f,hf,eq⟩ := h.up _ (show path (v,b) (zeroRow Y) ∈ plant I J from
    Or.inr ⟨_,_,hz,rfl⟩)
  have fit : Fits f (center e v) := fit_center.mpr fun i =>
    (congrFun eq (.inl (key v i))).trans (hit v b i)
  refine ⟨f,hf,fun y c hy => ?_⟩
  rcases Finset.mem_insert.mp hy with a|a
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    exact (congrFun eq (.inl (pivot i₀ v))).trans (split_here v c i₀)
  exact fit _ _ a

lemma Shows.include_group (h : Shows H (plant I J) e) (v : Group I) (i₀ i : I) (b : Bool) :
    version H (center e (release v i b)) ⊆
      version H (swapIn (center e v) (obs e v i) (point e (pivot i₀ v)) b) := by
  intro f hf
  obtain ⟨c,eq⟩ := h.where_center i₀ hf
  refine ⟨hf.1,fun y d hy => ?_⟩
  rcases Finset.mem_insert.mp hy with a|a
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    exact (eq _).trans (split_there v i₀ i d c)
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp a
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp mem
  have ji : j ≠ i := fun e' => ne (he.symm.trans (congrArg (obs e v) e'))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he.symm
  exact (eq _).trans (other_hit v ji b c)

lemma Shows.minimum [Fintype X] (h : Shows H (plant I J) e)
    (w : (X → Bool) → ℕ) (i₀ : I) :
    ∃ v : Group I, ∀ p ∈ center e v, ∀ b,
      mass H w (center e v) ≤ mass H w (swapIn (center e v) p (point e (pivot i₀ v)) b) := by
  obtain ⟨v,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun u => mass H w (center e u)) ⟨none,Finset.mem_univ _⟩
  refine ⟨v,fun p hp b => ?_⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  apply le_trans (hm (release v i b) (Finset.mem_univ _))
  unfold mass
  apply Finset.sum_le_sum_of_subset
  exact fun _ hg => Set.mem_toFinset.mpr
    (h.include_group v i₀ i b (Set.mem_toFinset.mp hg))

def Passes (J : Set (Y → Bool)) (n : ℕ) :=
  ∀ {X : Type} [Fintype X] {H : Set (X → Bool)} {e : Y ↪ X}, Shows H J e → Tests n H

theorem plant_passes {n : ℕ} (hz : zeroRow _ ∈ J) (prev : Passes J n) :
    Passes (plant (Fin (n+1)) J) (n+1) := by
  intro X _ H e h w
  let i₀ : Fin (n+1) := 0
  obtain ⟨v,le⟩ := h.minimum w i₀
  have rv := h.extend hz v i₀
  have leg : Legal H (n+1) (center e v) :=
    ⟨below (rv false) (Finset.subset_insert _ _), (width e v).trans (Fintype.card_fin _)⟩
  refine ⟨center e v,leg,?_,?_,point e (pivot i₀ v),free e v i₀,fun b =>
    ⟨rv b,fun p hp => le p hp b,prev (h.child hz (v,b) _ _ (split_here _ _ _))⟩⟩
  · intro p hp
    rw [two_mul,← mass_insert H w ((center e v).erase p) (point e (pivot i₀ v))]
    exact Nat.add_le_add (le p hp false) (le p hp true)
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact prev (h.child hz (v,false) _ _ (hit v false i))

#print axioms Shows.minimum
#print axioms plant_passes

end SampleCompression.SeedResearch.Exchange.Block
