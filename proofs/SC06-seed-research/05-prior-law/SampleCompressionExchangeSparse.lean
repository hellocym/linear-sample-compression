import SampleCompressionExchangeFilter

/-! A trace which survives a short filter must allow two answers
at many coordinates. Count these incidences in the other direction. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D U : Finset X}
variable {k d L a c : ℕ} {F : Finset (Sample X)} {T B : Sample X}

def version (H : Set (X → Bool)) (B : Sample X) := {g | g ∈ H ∧ Fits g B}

noncomputable def flexible (H : Set (X → Bool)) (D U : Finset X) (T : Sample X) :=
  Finset.univ.filter fun p : ↥T => U ∈ patterns D (either H D p.val.1)

lemma many_flexible {g r : X → Bool} (hg : g ∈ H) (hr : r ∈ H)
    (eg : label D g = U) (er : label D r = U)
    (bad : T.card < 3*(errors T r).card) (good : 4*(errors T g).card < T.card) :
    T.card ≤ 12*(flexible H D U T).card := by
  have sub : errors T r ⊆ errors T g ∪ flexible H D U T := by
    intro p hp
    have he := (Finset.mem_filter.mp hp).2
    apply Finset.mem_union.mpr
    by_cases eq : g p.val.1 = p.val.2
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        realizes.mpr ⟨g,⟨hg,fun b => ?_⟩,eg⟩⟩)
      by_cases hb : g p.val.1 = b
      · exact ⟨g,hg,hb,rfl⟩
      refine ⟨r,hr,?_,er.trans eg.symm⟩
      have n : r p.val.1 ≠ g p.val.1 := by rwa [eq]
      cases e : g p.val.1 <;> cases f : r p.val.1 <;> cases b <;>
        simp_all only
    exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

lemma count_flexible {P : Finset (Finset X)}
    (lim : ∀ p ∈ T, a * tr (either H D p.1) D ≤ c)
    (low : ∀ U ∈ P, T.card ≤ 12*(flexible H D U T).card) (ht : 0 < T.card) :
    a * P.card ≤ 12*c := by
  have lo : P.card*T.card ≤ 12*∑ U ∈ P, (flexible H D U T).card := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum low
  have hi : a*(∑ U ∈ P, (flexible H D U T).card) ≤ T.card*c := by
    simp only [flexible,Finset.card_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    have eq : T.card*c = ∑ _ : ↥T, c := by simp
    rw [eq]
    apply Finset.sum_le_sum
    intro p _
    rw [← Finset.card_filter]
    exact (Nat.mul_le_mul_left a (Finset.card_le_card
      (show P.filter (· ∈ patterns D (either H D p.val.1)) ⊆
        patterns D (either H D p.val.1) from fun _ e => (Finset.mem_filter.mp e).2))).trans
      (lim _ p.property)
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [Nat.mul_assoc,Nat.mul_assoc,show c*T.card = T.card*c by ring]
  exact (Nat.mul_le_mul_left a lo).trans (by
    rw [mul_left_comm a 12]
    exact Nat.mul_le_mul_left _ hi)

theorem sparse [Fintype X] (h : Core J k F) (hd : VCAtMost H d) (hp : 0 < d)
    (hl : 18*L ≤ k) (hk : 0 < k) (hm : tr H D < 2^L)
    (lim : ∀ T ∈ F, ∀ p ∈ T, a * tr (either H D p.1) D ≤ c) :
    ∃ T ∈ F, ∃ B ⊆ T, B.card ≤ 32*d ∧ a * tr (version H B) D ≤ 12*c := by
  have r : ∀ U : Finset X, ∃ g, U ∈ patterns D H → g ∈ H ∧ label D g = U := by
    intro U
    by_cases hu : U ∈ patterns D H
    · obtain ⟨g,hg,eg⟩ := realizes.mp hu
      exact ⟨g,fun _ => ⟨hg,eg⟩⟩
    exact ⟨fun _ => false,fun e => (hu e).elim⟩
  choose f hf using r
  obtain ⟨T,ht,B,hb,bs,bad,good⟩ := separate h hd hp ((patterns D H).image f)
    (Finset.card_image_le.trans_lt hm) hk hl
  refine ⟨T,ht,B,hb,bs,count_flexible (lim T ht) ?_ (by rwa [(h.legal T ht).2])⟩
  intro U hu
  obtain ⟨g,⟨hg,fit⟩,rfl⟩ := realizes.mp hu
  have m := mem_patterns D hg
  exact many_flexible hg (hf _ m).1 rfl (hf _ m).2
    (bad _ (Finset.mem_image_of_mem f m)) (good _ hg fit)

#print axioms sparse

end SampleCompression.SeedResearch.Exchange
