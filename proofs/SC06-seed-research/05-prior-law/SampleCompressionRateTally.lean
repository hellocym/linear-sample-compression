import SampleCompressionRateBootstrap
import Mathlib.Data.Sym.Card

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {A X : Type} [Fintype A]

def histogram (u : A → X) : Sym X (Fintype.card A) :=
  ⟨Finset.univ.val.map u,by simp⟩

lemma hist_perm {u v : A → X} (eq : histogram u = histogram v) :
    ∃ σ : Equiv.Perm A, ∀ i, v (σ i) = u i := by
  have card (x : X) : Fintype.card {a // u a = x} = Fintype.card {a // v a = x} := by
    have e := congrArg (fun t : Sym X (Fintype.card A) => t.val.count x) eq
    simp only [histogram,Multiset.count_map,← Finset.filter_val,Finset.card_val] at e
    simpa only [Fintype.card_subtype,eq_comm] using e
  let b := fun x => Fintype.equivOfCardEq (card x)
  exact ⟨Equiv.ofFiberEquiv b,Equiv.ofFiberEquiv_map b⟩

lemma space [Fintype X] {n : ℕ} (h : Fintype.card X ≤ n) :
    Fintype.card (Sym X n) ≤ 2^(2*n) := by
  rw [Sym.card_sym_eq_choose]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma mean_reindex {B : Type} [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    avg (fun a => f (e a)) = avg f := by
  rw [avg,avg,Equiv.sum_comp,Fintype.card_congr e]

#print axioms hist_perm
#print axioms space

end Resampling

end
end SampleCompression.SeedResearch.Rate
