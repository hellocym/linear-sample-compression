import SampleCompressionFiniteTransport
import SampleCompressionUpstreamAdapter
import Compactness
import Mathlib.Data.Fintype.BigOperators

/-! Local adapter for Li (2026), Entropy-estimates-v1.0.0, preserving
its fixed b-bit alphabet and cost. The upstream namespace is isolated
as LiSampleCompression during replay to avoid local identifier collisions. -/
namespace SampleCompression.FiniteTransport
open SampleCompression.SideInformation
universe u

def LiQuadraticStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ),
    H.Nonempty → 1 ≤ d →
    (∀ S, LiSampleCompression.Compactness.Shattered H S → S.card ≤ d) →
    ∃ k b : ℕ, k+b ≤ C*d^2 ∧ LiSampleCompression.Compactness.Compressible H k b

theorem side_of_li {X : Type} {H : Set (X → Bool)} {k b : ℕ}
    (h : LiSampleCompression.Compactness.Compressible H k b) :
    SideCompressible H k b := by
  classical
  let rank : (Fin b → Bool) ≃ Fin (2^b) :=
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_pi_const]; simp))
  obtain ⟨e,d,ho⟩ := h
  let enc (S : Sample X) : Sample X × Fin (2^b) := ((e S).1,rank (e S).2)
  let dec (m : Sample X × Fin (2^b)) : X → Bool := d (m.1,rank.symm m.2)
  refine ⟨enc,dec,?_⟩
  rintro S ⟨f,hf,hfit⟩
  have hr : LiSampleCompression.Compactness.Realizable H S :=
    ⟨f,hf,fun z hz => hfit z.1 z.2 hz⟩
  obtain ⟨hsub,hcard,hd⟩ := ho S hr
  refine ⟨hsub,hcard,?_⟩
  intro x y hxy
  simpa [enc,dec] using hd (x,y) hxy

theorem quadratic_with_bits_of_li (hli : LiQuadraticStatement) :
    QuadraticWithBits.{0} := by
  obtain ⟨C,hC,hli⟩ := hli
  refine ⟨C,?_⟩
  intro X H d hd hv
  by_cases he : H.Nonempty
  · obtain ⟨k,b,hkb,hscheme⟩ := hli X H d he hd (fun S hS => hv S hS)
    exact ⟨k,b,by simpa [pow_two,Nat.mul_assoc] using hkb,side_of_li hscheme⟩
  · refine ⟨0,0,by simp,fun _ => (∅,⟨0,by decide⟩),fun _ _ => false,?_⟩
    rintro S ⟨f,hf,_⟩
    exact (he ⟨f,hf⟩).elim

theorem quadratic_no_bits_of_li (hli : LiQuadraticStatement) :
    QuadraticNoBits.{u} := by
  obtain ⟨C,hC⟩ := quadratic_bridge (quadratic_with_bits_of_li hli) bit_elimination
  exact quadraticNoBits_of_fin ⟨C,fun n => hC (Fin n)⟩

#print axioms side_of_li
#print axioms quadratic_with_bits_of_li
#print axioms quadratic_no_bits_of_li

end SampleCompression.FiniteTransport
