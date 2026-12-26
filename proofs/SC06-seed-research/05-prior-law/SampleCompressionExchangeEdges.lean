import SampleCompressionExchangeSplit

/-! One-inclusion counting in the form of a deletion inequality. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {D U : Finset X} {H : Set (X → Bool)} {x : X} {d : ℕ}

def Within (H : Set (X → Bool)) (D : Finset X) (d : ℕ) :=
  ∀ U ⊆ D, Shatters H U → U.card ≤ d

lemma lift_split (hu : U ⊆ D) (hs : Shatters (either H D x) U) :
    Shatters H (insert x U) := by
  intro b
  obtain ⟨g,⟨_,he⟩,fit⟩ := hs b
  obtain ⟨f,hf,hb,eq⟩ := he (b x)
  refine ⟨f,hf,fun y hy => ?_⟩
  rcases Finset.mem_insert.mp hy with h|h
  · exact h.symm ▸ hb
  exact (label_eq.mp eq y (hu h)).trans (fit y h)

theorem delete_count (hd : Within H D d) :
    D.card * tr H D ≤ d * tr H D + ∑ y ∈ D, tr H (D.erase y) := by
  induction D using Finset.induction_on generalizing H d with
  | empty => simp
  | @insert x D hx ih =>
    have hv : Within H D d := fun U hu => hd U (hu.trans (Finset.subset_insert _ _))
    have first := ih hv
    let J := either H D x
    have low (U : Finset X) (hu : U ⊆ D) (hs : Shatters J U) : U.card+1 ≤ d := by
      have he := hd (insert x U) (Finset.insert_subset_insert x hu) (lift_split hu hs)
      rwa [Finset.card_insert_of_notMem (fun h => hx (hu h))] at he
    have second : D.card * tr J D + tr J D ≤ d * tr J D + ∑ y ∈ D, tr J (D.erase y) := by
      cases d with
      | zero =>
        have e : tr J D = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro W hw
          obtain ⟨g,hg,_⟩ := realizes.mp hw
          have h0 := low ∅ (Finset.empty_subset _)
            (fun _ => ⟨g,hg,by simp⟩)
          omega
        simp [e]
      | succ a =>
        have ha : Within J D a := fun U hu hs => Nat.le_of_succ_le_succ (low U hu hs)
        have hh := ih ha
        rw [Nat.succ_mul]
        omega
    have sub : (∑ y ∈ D, tr H (D.erase y)) + (∑ y ∈ D, tr J (D.erase y)) ≤
        ∑ y ∈ D, tr H ((insert x D).erase y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro y hy
      have ne : x ≠ y := fun h => hx (h.symm ▸ hy)
      rw [Finset.erase_insert_of_ne ne, tr_step H (fun h => hx (Finset.mem_of_mem_erase h))]
      exact Nat.add_le_add_left (tr_mono _ (either_mono H x (Finset.erase_subset y D))) _
    rw [Finset.sum_insert hx,Finset.erase_insert hx,Finset.card_insert_of_notMem hx,tr_step H hx]
    change (D.card+1)*(tr H D + tr J D) ≤ d*(tr H D + tr J D) + _
    rw [Nat.succ_mul,Nat.mul_add,Nat.mul_add d]
    omega

theorem split_bound (hd : VCAtMost H d) (hx : x ∉ D)
    (hm : ∀ y ∈ D, tr H (insert x (D.erase y)) ≤ tr H D) :
    (D.card+1-d)*tr (either H D x) D ≤ d*tr H D := by
  have h := delete_count (D := insert x D) (fun U _ => hd U)
  have le : ∑ y ∈ insert x D, tr H ((insert x D).erase y) ≤
      ∑ _y ∈ insert x D, tr H D := by
    apply Finset.sum_le_sum
    intro y hy
    rcases Finset.mem_insert.mp hy with h|h
    · subst y; rw [Finset.erase_insert hx]
    have ne : x ≠ y := fun he => hx (he.symm ▸ h)
    rw [Finset.erase_insert_of_ne ne]
    exact hm y h
  have hv := h.trans (Nat.add_le_add_left le _)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_insert_of_notMem hx,tr_step H hx,
    Nat.mul_add,Nat.mul_add d] at hv
  rw [Nat.sub_mul]
  omega

#print axioms delete_count
#print axioms split_bound

end SampleCompression.SeedResearch.Exchange
