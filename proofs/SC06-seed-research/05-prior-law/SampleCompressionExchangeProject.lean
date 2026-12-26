import SampleCompressionExchangeFamily

/-! A family on a disjoint union has a slice on which every
permitted new input lies on the right. Choose the split closest to
the two requested budgets before selecting the left sample. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

def gap (m k : ℕ) := (m-k)+(k-m)

noncomputable def slice (R : Finset (Sample (X ⊕ Y))) (m : ℕ) :=
  (R.image leftSample).filter fun A => A.card = m

lemma mem_slice : A ∈ slice R m ↔ A.card = m ∧ ∃ B, mergeSamples A B ∈ R := by
  constructor
  · intro e
    obtain ⟨mem,ac⟩ := Finset.mem_filter.mp e
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨ac,_,by rwa [join_parts]⟩
  rintro ⟨ac,B,hb⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,hb,merge_left _ _⟩,ac⟩

lemma move_project {x : X} (mv : Move (ProductClass H J) R (mergeSamples A B) (.inl x))
    (ac : A.card = m) : Move H (slice R m) A x := by
  have fr : Fresh A x := fun b e => mv.1 b (merge_inl.mpr e)
  refine ⟨fr,fun b => ⟨?_,?_⟩⟩
  · have real := (mv.2 b).1
    rw [join_add_l,join_real] at real
    exact real.1
  rintro ⟨y,c⟩ hp
  have he := (mv.2 b).2 _ (merge_inl.mpr hp)
  rw [swapIn,join_erase_l,join_add_l] at he
  exact mem_slice.mpr ⟨(swap_card fr b hp).trans ac,B,he⟩

def RightOnly (H : Set (X → Bool)) (J : Set (Y → Bool))
    (R : Finset (Sample (X ⊕ Y))) (A : Sample X) :=
  ∀ B, mergeSamples A B ∈ R → ∀ x, ¬ Move (ProductClass H J) R (mergeSamples A B) (.inl x)

lemma fixed_left (h : Core (ProductClass H J) (k+l) R) (hc : Clear H k)
    (hm : (slice R m).Nonempty)
    (best : ∀ U V, mergeSamples U V ∈ R → gap m k ≤ gap U.card k) :
    ∃ A ∈ slice R m, RightOnly H J R A := by
  by_cases le : k ≤ m
  · by_contra! bad
    apply hc.mono le (slice R m)
    refine ⟨hm,?_,?_⟩
    · intro U hu
      obtain ⟨ec,V,hv⟩ := mem_slice.mp hu
      exact ⟨(join_real.mp (h.legal _ hv).1).1,ec⟩
    intro U hu
    have ex := bad U hu
    unfold RightOnly at ex
    push Not at ex
    obtain ⟨V,_,x,mv⟩ := ex
    exact ⟨x,move_project mv (mem_slice.mp hu).1⟩
  obtain ⟨U,hu⟩ := hm
  have ec := (mem_slice.mp hu).1
  refine ⟨U,hu,?_⟩
  intro V hv x mv
  have size := (join_card _ _).symm.trans (h.legal _ hv).2
  obtain ⟨⟨y,c⟩,hy⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have next := (mv.2 false).2 _ (merge_inr.mpr hy)
  rw [swapIn,join_erase_r,join_add_l] at next
  have small := best _ _ next
  have fr : (x,false) ∉ U := fun e => mv.1 false (merge_inl.mpr e)
  rw [Finset.card_insert_of_notMem fr] at small
  unfold gap at small
  omega

lemma choose_slice (h : Core (ProductClass H J) (k+l) R) (hc : Clear H k) :
    ∃ A : Sample X, A.card ≤ k ∧ (∃ B, mergeSamples A B ∈ R) ∧ RightOnly H J R A := by
  obtain ⟨T,ht,hm⟩ := Finset.exists_min_image R
    (fun S => gap (leftSample S).card k) h.nonempty
  let m := (leftSample T).card
  have ne : (slice R m).Nonempty :=
    ⟨_,mem_slice.mpr ⟨rfl,rightSample T,by rwa [join_parts]⟩⟩
  have best (U V) (hv : mergeSamples U V ∈ R) : gap m k ≤ gap U.card k := by
    simpa only [merge_left] using hm _ hv
  obtain ⟨U,hu,only⟩ := fixed_left h hc ne best
  obtain ⟨ec,V,hv⟩ := mem_slice.mp hu
  refine ⟨U,?_,⟨V,hv⟩,only⟩
  by_contra! lt
  obtain ⟨⟨x,b⟩,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨y|y,mv⟩ := h.move _ hv
  · exact only V hv y mv
  have next := (mv.2 false).2 _ (merge_inl.mpr hx)
  rw [swapIn,join_erase_l,join_add_r] at next
  have small := best _ _ next
  have len := Finset.card_erase_add_one hx
  unfold gap at small
  omega

theorem Clear.product (hc : Clear H k) (hd : Clear J l) :
    Clear (ProductClass H J) (k+l) := by
  intro R h
  obtain ⟨U,uc,⟨V,hv⟩,only⟩ := choose_slice h hc
  let E := (R.image rightSample).filter fun W => mergeSamples U W ∈ R
  have membership (W) : W ∈ E ↔ mergeSamples U W ∈ R :=
    ⟨fun e => (Finset.mem_filter.mp e).2,fun e =>
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,e,merge_right _ _⟩,e⟩⟩
  apply hd.mono (show l ≤ k+l-U.card by omega) E
  refine ⟨⟨V,(membership _).mpr hv⟩,?_,?_⟩
  · intro W hw
    obtain ⟨real,eq⟩ := h.legal _ ((membership _).mp hw)
    rw [join_card] at eq
    exact ⟨(join_real.mp real).2,by omega⟩
  intro W hw
  have mem := (membership _).mp hw
  obtain ⟨x|y,mv⟩ := h.move _ mem
  · exact (only _ mem x mv).elim
  refine ⟨y,fun b e => mv.1 b (merge_inr.mpr e),fun b => ⟨?_,?_⟩⟩
  · have real := (mv.2 b).1
    rw [join_add_r,join_real] at real
    exact real.2
  rintro ⟨z,c⟩ hp
  have he := (mv.2 b).2 _ (merge_inr.mpr hp)
  rwa [swapIn,join_erase_r,join_add_r,← membership] at he

#print axioms choose_slice
#print axioms Clear.product

end SampleCompression.SeedResearch.Exchange
