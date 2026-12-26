import SampleCompressionRateCounts

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

/-! Index all outputs of an order-independent rule on a fixed set
of at most n input points by 2n bits. -/
variable {A Z X : Type} [Fintype A]

def SymmetricRule (g : (A → Z) → X → Bool) :=
  ∀ u v : A → Z, ∀ σ : Equiv.Perm A, (∀ i, v (σ i) = u i) → g u = g v

abbrev Tags (A : Type) [Fintype A] := Fin (2^(2*Fintype.card A))

lemma menu_at {K : ℕ} (hk : Fintype.card A ≤ K) (g : (A → Z) → X → Bool) (hs : SymmetricRule g) (T : Finset Z) :
    ∃ D : TwoKeys.Msg (2*K) → X → Bool, ∀ u : A → Z, (∀ i, u i ∈ T) →
      T.card ≤ K → ∃ j, D j = g u := by
  by_cases size : T.card ≤ K
  · have cap : Fintype.card (Sym ↥T (Fintype.card A)) ≤ Fintype.card (TwoKeys.Msg (2*K)) := by
      rw [Fintype.card_fin,Sym.card_sym_eq_choose,Fintype.card_coe]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cap
    let R := fun (j : TwoKeys.Msg (2*K)) (v : A → ↥T) => e (histogram v) = j
    let D := fun j : TwoKeys.Msg (2*K) => if hj : ∃ v, R j v then g (fun i => (hj.choose i).val)
      else fun _ => false
    refine ⟨D,fun u valid _ => ?_⟩
    let t := fun i => (⟨u i,valid i⟩ : ↥T)
    let j := e (histogram t)
    have ex : ∃ v, R j v := ⟨t,rfl⟩
    have eq : histogram ex.choose = histogram t := e.injective ex.choose_spec
    obtain ⟨σ,he⟩ := hist_perm eq
    refine ⟨j,?_⟩
    unfold D
    rw [dite_eq_left ex]
    exact hs _ _ σ (fun i => congrArg Subtype.val (he i))
  exact ⟨fun _ _ => false,fun _ _ bad => False.elim (size bad)⟩

lemma menu (g : (A → Z) → X → Bool) (hs : SymmetricRule g) (T : Finset Z) :
    ∃ D : Tags A → X → Bool, ∀ u : A → Z, (∀ i, u i ∈ T) →
      T.card ≤ Fintype.card A → ∃ j, D j = g u :=
  menu_at le_rfl g hs T

variable {L m : ℕ}
def ensemble (H : Set (X → Bool)) (u : Slots L m → X × Bool) (x : X) :=
  combined (fun v => learn H v x) u

lemma ensemble_rule (H : Set (X → Bool)) :
    SymmetricRule (ensemble (L := L) (m := m) H) := by
  intro u v σ eq
  funext x
  exact permute_vote _ σ eq

#print axioms menu
#print axioms ensemble_rule

end Resampling

end
end SampleCompression.SeedResearch.Rate
