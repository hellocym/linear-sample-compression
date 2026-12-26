import SampleCompressionRatePreserve

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {X : Type} {H : Set (X → Bool)} {d : ℕ}

def cost (d t : ℕ) := 16*(384*d*t+d)+2

def Series (H : Set (X → Bool)) (d : ℕ) (R : Sample X → X → Bool) :=
  ∀ t : ℕ, 0 < t → ∀ S, Realizable H S → S.Nonempty →
    ∃ n : ℕ, 0 < n ∧ ∃ f : Fin n → X → Bool,
      (∀ x ∈ S, avg (fun i => bit (f i x.1 ≠ x.2)) ≤ (1/2:ℚ)^t) ∧
      ∀ i, ∀ C : Sample X, C ⊆ S → C.card ≤ d →
        ∃ U : Sample X, U ⊆ S ∧ U.card ≤ cost d t ∧
          ∀ x ∈ S, (x ∈ C ∨ f i x.1 = x.2) → R U x.1 = x.2

theorem series (hd : VCAtMost H d) (hp : 0 < d) :
    ∃ R, Series H d R := by
  let K := fun t => 384*d*t+d
  let A := fun t => Slots (6*t) (64*d)
  have card (t : ℕ) : Fintype.card (A t) = 384*d*t := by simp [A,Slots]; ring
  have inj : Function.Injective K := by
    intro a b eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 384*d) (Nat.add_right_cancel eq)
  obtain ⟨R,rule⟩ := parallel (A := A) (fun _ => ensemble H)
    (fun _ => ensemble_rule H) K inj (fun t => by rw [card]; exact Nat.le_add_right _ _)
  refine ⟨R,fun t ht S hs ne => ?_⟩
  obtain ⟨p,sum,acc⟩ := reservoir hd hp hs ne
  have pp := Finset.card_pos.mpr ne
  have live : Nonempty (Positions p) := Fintype.card_pos_iff.mp (by rw [count,sum]; positivity)
  let z := fun j : Positions p => j.1.val
  let W := A t → Positions p
  let e := (Fintype.equivFin W).symm
  let f := fun u : W => ensemble H (z ∘ u)
  refine ⟨Fintype.card W,Fintype.card_pos,f ∘ e,?_,?_⟩
  · intro x hx
    apply le_trans (mean_reindex e (fun a => bit (f a x.1 ≠ x.2))).le
    apply le_trans (error_bound (m := 64*d) (fun v => learn H v x.1) z x.2 (acc x hx) (6*t))
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  · intro i C cs sz
    obtain ⟨a,_,fit⟩ := hs
    exact rule t S ⟨a,fit⟩ (z ∘ e i) (fun j => (e i j).1.property) C cs
      (by rw [card]; unfold K; omega)

#print axioms series

end Resampling

end
end SampleCompression.SeedResearch.Rate
