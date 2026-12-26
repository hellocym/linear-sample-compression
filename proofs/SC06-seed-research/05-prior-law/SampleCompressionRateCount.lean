import SampleCompressionExchangeRatio
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Count how many k-point messages contain a given smaller key. -/
variable {A : Type} {S T : Finset A} {k u : ℕ}

lemma many_choices (hu : 1 ≤ u) {m : ℕ} (h : u*k ≤ m) : u^k ≤ m.choose k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => exact False.elim ((Nat.not_le_of_gt (Nat.mul_pos hu (Nat.succ_pos k))) h)
    | succ m =>
      have sm : u*k ≤ m := by rw [Nat.mul_succ] at h; omega
      apply le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm (u^k)]
      exact Nat.mul_le_mul h (ih sm)

lemma extension_count (ht : T ⊆ S) (hk : T.card ≤ k)
    (hu : 1 ≤ u) (h : u*k ≤ S.card) :
    u^(k-T.card) ≤ ((S.powersetCard k).filter (T ⊆ ·)).card := by
  have sub : u*(k-T.card) ≤ (S \ T).card := by
    rw [Finset.card_sdiff_of_subset ht,Nat.mul_sub]
    have := Nat.mul_le_mul_right T.card hu
    rw [one_mul] at this
    omega
  have aux := many_choices hu sub
  rw [← Finset.card_powersetCard] at aux
  refine aux.trans (Finset.card_le_card_of_injOn (fun D => T ∪ D) ?_ ?_)
  · intro D hd
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hd
    have ds : Disjoint T D :=
      Finset.disjoint_left.mpr fun x hx dx => (Finset.mem_sdiff.mp (hs dx)).2 hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset ht (hs.trans Finset.sdiff_subset),
       by rw [Finset.card_union_of_disjoint ds,hc]; omega⟩, Finset.subset_union_left⟩
  · have back (D : Finset A) (hd : D ∈ (S \ T).powersetCard (k-T.card)) :
        (T ∪ D) \ T = D := by
      ext x
      have hx := (Finset.mem_powersetCard.mp hd).1
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun a => ⟨Or.inr a,(Finset.mem_sdiff.mp (hx a)).2⟩⟩
    intro D hd E he eq
    exact (back D hd).symm.trans ((congrArg (· \ T) eq).trans (back E he))

lemma pow_sum (S : Finset A) (p : ℝ) :
    ∑ T ∈ S.powerset, p^T.card = (1+p)^S.card := by
  simpa only [Finset.prod_const] using
    (Finset.prod_one_add (f := fun _ : A => p) S).symm

#print axioms extension_count

end
end SampleCompression.SeedResearch.Rate
