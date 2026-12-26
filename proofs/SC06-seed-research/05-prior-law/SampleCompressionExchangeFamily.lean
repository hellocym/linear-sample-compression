import SampleCompressionExchangeGap

/-! Monotonicity of the obstruction and elementary identities
for splitting an unordered sample into two independent blocks. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

def Clear (H : Set (X → Bool)) (k : ℕ) := ∀ F, ¬ Core H k F

theorem Clear.mono (hc : Clear H k) (le : k ≤ m) : Clear H m := by
  intro E h
  let D := E.biUnion fun T => T.powersetCard k
  have mem (U) : U ∈ D ↔ ∃ T ∈ E, U ⊆ T ∧ U.card = k := by
    simp only [D,Finset.mem_biUnion,Finset.mem_powersetCard]
  obtain ⟨V,hv⟩ := h.nonempty
  obtain ⟨S,sv,sc⟩ := Finset.exists_subset_card_eq (show k ≤ V.card by
    rwa [(h.legal _ hv).2])
  apply hc D
  refine ⟨⟨S,(mem S).mpr ⟨V,hv,sv,sc⟩⟩,?_,?_⟩
  · intro U hu
    obtain ⟨T,ht,ut,eq⟩ := (mem U).mp hu
    exact ⟨below (h.legal _ ht).1 ut,eq⟩
  intro U hu
  obtain ⟨T,ht,ut,eq⟩ := (mem U).mp hu
  obtain ⟨x,fr,mv⟩ := h.move T ht
  have ux : Fresh U x := fun b e => fr b (ut e)
  refine ⟨x,ux,fun b => ⟨below (mv b).1 (Finset.insert_subset_insert _ ut),?_⟩⟩
  intro p hp
  refine (mem _).mpr ⟨_,(mv b).2 p (ut hp),?_,(swap_card ux b hp).trans eq⟩
  exact Finset.insert_subset_insert _ (Finset.erase_subset_erase _ ut)

lemma merge_inl {x : X} {b : Bool} : (Sum.inl x,b) ∈ mergeSamples A B ↔ (x,b) ∈ A :=
  (leftSample_mem (p := (x,b)) (S := mergeSamples A B)).symm.trans (by rw [merge_left])

lemma merge_inr {y : Y} {b : Bool} : (Sum.inr y,b) ∈ mergeSamples A B ↔ (y,b) ∈ B :=
  (rightSample_mem (p := (y,b)) (S := mergeSamples A B)).symm.trans (by rw [merge_right])

lemma join_parts (T : Sample (X ⊕ Y)) :
    mergeSamples (leftSample T) (rightSample T) = T := by
  ext ⟨x,b⟩
  cases x with
  | inl x => exact merge_inl.trans (leftSample_mem (p := (x,b)))
  | inr y => exact merge_inr.trans (rightSample_mem (p := (y,b)))

lemma join_eq {U : Sample X} {V : Sample Y} :
    mergeSamples A B = mergeSamples U V ↔ A = U ∧ B = V := by
  constructor
  · intro h
    exact ⟨by simpa only [merge_left] using congrArg leftSample h,
      by simpa only [merge_right] using congrArg rightSample h⟩
  rintro ⟨rfl,rfl⟩; rfl

lemma join_card (A : Sample X) (B : Sample Y) :
    (mergeSamples A B).card = A.card + B.card := by
  have ds : Disjoint (A.map (leftEmbed (Y := Y))) (B.map (rightEmbed (X := X))) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hp
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hq
    have e : Sum.inl a.1 = (Sum.inr b.1 : X ⊕ Y) := congrArg Prod.fst (ha.trans hb.symm)
    contradiction
  rw [mergeSamples,Finset.card_union_of_disjoint ds,Finset.card_map,Finset.card_map]

lemma join_real :
    Realizable (ProductClass H J) (mergeSamples A B) ↔ Realizable H A ∧ Realizable J B := by
  constructor
  · rintro ⟨_,⟨f,hf,g,hg,rfl⟩,fit⟩
    exact ⟨⟨f,hf,fun _ _ e => fit _ _ (merge_inl.mpr e)⟩,
      ⟨g,hg,fun _ _ e => fit _ _ (merge_inr.mpr e)⟩⟩
  rintro ⟨⟨f,hf,ff⟩,⟨g,hg,fg⟩⟩
  refine ⟨_,⟨f,hf,g,hg,rfl⟩,?_⟩
  rintro (x|y) b h
  · exact ff _ _ (merge_inl.mp h)
  exact fg _ _ (merge_inr.mp h)

-- Match the equality instance in the polymorphic definitions of Move and swapIn.
noncomputable section
local instance (priority := high) sumChoice : DecidableEq (X ⊕ Y) :=
  fun _ _ => Classical.propDecidable _

lemma join_add_l (A : Sample X) (B : Sample Y) (x : X) (b : Bool) :
    insert (Sum.inl x,b) (mergeSamples A B) = mergeSamples (insert (x,b) A) B := by
  ext ⟨u,c⟩
  cases u <;> simp [merge_inl,merge_inr]

lemma join_add_r (A : Sample X) (B : Sample Y) (y : Y) (b : Bool) :
    insert (Sum.inr y,b) (mergeSamples A B) = mergeSamples A (insert (y,b) B) := by
  ext ⟨u,c⟩
  cases u <;> simp [merge_inl,merge_inr]

lemma join_erase_l (A : Sample X) (B : Sample Y) (x : X) (b : Bool) :
    (mergeSamples A B).erase (Sum.inl x,b) = mergeSamples (A.erase (x,b)) B := by
  ext ⟨u,c⟩
  cases u <;> simp [merge_inl,merge_inr]

lemma join_erase_r (A : Sample X) (B : Sample Y) (y : Y) (b : Bool) :
    (mergeSamples A B).erase (Sum.inr y,b) = mergeSamples A (B.erase (y,b)) := by
  ext ⟨u,c⟩
  cases u <;> simp [merge_inl,merge_inr]

end

#print axioms Clear.mono

end SampleCompression.SeedResearch.Exchange
