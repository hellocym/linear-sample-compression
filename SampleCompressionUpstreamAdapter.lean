import SampleCompressionFiniteTransport
import Unordered

/-! Adapter for Zhou--Rong--Lin, arXiv:2612.25653v1, Proposition 11.
The upstream code is unchanged; this file only connects it to the local model. -/
namespace SampleCompression.FiniteTransport

open SampleCompression.SideInformation
universe u

theorem fin_bit_elimination : FinBitElimination := by
  classical
  intro n H k b hpos hs
  obtain ⟨e,d,he⟩ := hs
  let Q : Sample (Fin n) → Prop := Realizable H
  let firstDecoder (s : Sample (Fin n)) (x : Fin n) : Bool := decide ((x,true) ∈ s)
  let D (t : Sample (Fin n)) (j : Fin (2^b)) : Fin n → Bool := d (t,j)
  have first : ∀ s, Q s → ∃ a : Sample (Fin n),
      a ⊆ s ∧ a.card = s.card ∧ (a = s ∨ a.card % 4 = 3) ∧
        TwoKeys.Correct (firstDecoder a) s := by
    intro s hr
    refine ⟨s,Finset.Subset.rfl,rfl,Or.inl rfl,?_⟩
    obtain ⟨f,_,hf⟩ := hr
    rintro ⟨x,y⟩ hp
    cases y
    · simp only [firstDecoder,decide_eq_false_iff_not]
      intro ht
      have hc := (hf x false hp).symm.trans (hf x true ht)
      contradiction
    · simp [firstDecoder,hp]
  have second : ∀ s, Q s → ∃ t : Sample (Fin n), t ⊆ s ∧ t.card ≤ k ∧
      ∃ j : Fin (2^b), TwoKeys.Correct (D t j) s := by
    intro s hr
    obtain ⟨hsub,hcard,hfit⟩ := he s hr
    refine ⟨(e s).1,hsub,hcard,(e s).2,?_⟩
    rintro ⟨x,y⟩ hp
    simpa [D] using hfit x y hp
  obtain ⟨hnum,E,R,hER⟩ :=
    TwoKeys.unordered (X := Fin n) (A := Fin (2^b)) (k := k) (b := b)
      (by simp) hpos Q (fun s => s.card) firstDecoder D first second
  refine ⟨E,R,?_⟩
  intro s hs
  obtain ⟨hsub,hcard,hfit⟩ := hER s hs
  refine ⟨hsub,hcard.trans ((min_le_right _ _).trans ((min_le_right _ _).trans hnum)),?_⟩
  intro x y hp
  exact hfit (x,y) hp

theorem bit_elimination : BitElimination.{u} :=
  bitElimination_of_fin fin_bit_elimination

#print axioms fin_bit_elimination
#print axioms bit_elimination
end SampleCompression.FiniteTransport
