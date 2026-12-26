import SampleCompressionExchangeProject

/-! Keep one extra point on one of the two sides. Deleting a
point from the other side switches the position of the extra point. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

def Expanded (H : Set (X → Bool)) (F : Finset (Sample X)) (T : Sample X) :=
  ∃ U ∈ F, ∃ x, Move H F U x ∧ ∃ b, insert (x,b) U = T

lemma Expanded.legal (h : Core H k F) (ex : Expanded H F A) : Legal H (k+1) A := by
  obtain ⟨T,ht,x,mv,b,rfl⟩ := ex
  exact ⟨(mv.2 b).1,by rw [Finset.card_insert_of_notMem (mv.1 b),(h.legal _ ht).2]⟩

lemma Expanded.drop (ex : Expanded H F A) {p : X × Bool} (hp : p ∈ A) :
    A.erase p ∈ F := by
  obtain ⟨U,hu,x,mv,b,rfl⟩ := ex
  rcases Finset.mem_insert.mp hp with e|e
  · subst p; rwa [Finset.erase_insert (mv.1 b)]
  have ne : (x,b) ≠ p := fun eq => mv.1 b (eq.symm ▸ e)
  rw [Finset.erase_insert_of_ne ne]
  exact (mv.2 b).2 p e

theorem Core.product [Fintype X] [Fintype Y] (h : Core H k F) (j : Core J l G) :
    ∃ R, Core (ProductClass H J) (k+l+1) R := by
  let P (U : Sample X) (V : Sample Y) :=
    (U ∈ F ∧ Expanded J G V) ∨ (Expanded H F U ∧ V ∈ G)
  let R := Finset.univ.filter fun T => P (leftSample T) (rightSample T)
  have mem (U V) : mergeSamples U V ∈ R ↔ P U V := by
    simp only [R,Finset.mem_filter,Finset.mem_univ,merge_left,merge_right,true_and]
  obtain ⟨U,hu⟩ := h.nonempty
  obtain ⟨V,hv⟩ := j.nonempty
  obtain ⟨x,mx⟩ := h.move _ hu
  have init : Expanded H F (insert (x,true) U) := ⟨U,hu,x,mx,true,rfl⟩
  have parts (T) (ht : T ∈ R) : ∃ A B, T = mergeSamples A B ∧ P A B :=
    ⟨_,_,(join_parts T).symm,(Finset.mem_filter.mp ht).2⟩
  refine ⟨R,⟨_,(mem _ _).mpr (Or.inr ⟨init,hv⟩)⟩,?_,?_⟩
  · intro T ht
    obtain ⟨A,B,rfl,⟨a,b⟩|⟨a,b⟩⟩ := parts _ ht
    · obtain ⟨ra,ca⟩ := h.legal A a
      obtain ⟨rb,cb⟩ := b.legal j
      exact ⟨join_real.mpr ⟨ra,rb⟩,by rw [join_card,ca,cb]; omega⟩
    obtain ⟨ra,ca⟩ := a.legal h
    obtain ⟨rb,cb⟩ := j.legal B b
    exact ⟨join_real.mpr ⟨ra,rb⟩,by rw [join_card,ca,cb]; omega⟩
  intro T ht
  obtain ⟨A,B,rfl,⟨ha,hb⟩|⟨ha,hb⟩⟩ := parts _ ht
  · obtain ⟨y,mv⟩ := h.move A ha
    refine ⟨Sum.inl y,fun b e => mv.1 b (merge_inl.mp e),fun b => ⟨?_,?_⟩⟩
    · rw [join_add_l,join_real]
      exact ⟨(mv.2 b).1,(hb.legal j).1⟩
    rintro ⟨z|z,c⟩ he
    · rw [swapIn,join_erase_l,join_add_l,mem]
      exact Or.inl ⟨(mv.2 b).2 _ (merge_inl.mp he),hb⟩
    rw [swapIn,join_erase_r,join_add_l,mem]
    exact Or.inr ⟨⟨A,ha,y,mv,b,rfl⟩,hb.drop (merge_inr.mp he)⟩
  obtain ⟨y,mv⟩ := j.move B hb
  refine ⟨Sum.inr y,fun b e => mv.1 b (merge_inr.mp e),fun b => ⟨?_,?_⟩⟩
  · rw [join_add_r,join_real]
    exact ⟨(ha.legal h).1,(mv.2 b).1⟩
  rintro ⟨z|z,c⟩ he
  · rw [swapIn,join_erase_l,join_add_r,mem]
    exact Or.inl ⟨ha.drop (merge_inl.mp he),⟨B,hb,y,mv,b,rfl⟩⟩
  rw [swapIn,join_erase_r,join_add_r,mem]
  exact Or.inr ⟨ha,(mv.2 b).2 _ (merge_inr.mp he)⟩

#print axioms Core.product

end SampleCompression.SeedResearch.Exchange
