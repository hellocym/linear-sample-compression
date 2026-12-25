import SampleCompressionCombinatorial
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! SC04–05 interface. External results intentionally appear as propositions, not axioms.
The fixed side alphabet is Fin (2^b). The explicit powerset-pair ranking proves
that two marked subsets cost at most 2k bits. BitElimination is the positive-
budget version of Zhou–Rong–Lin 2026 Proposition 11; QuadraticWithBits is
Li 2026's cited total-budget bound for positive VC dimension. Their sources
have not been imported in this file; quadratic_bridge and seed_bridge are
conditional on the precise stated inputs. -/

namespace SampleCompression.SideInformation

open SampleCompression
universe u
variable {X : Type u}

/-- Fixed finite auxiliary alphabet of at most b bits. -/
def SideCompressible (H : Set (X → Bool)) (k b : ℕ) : Prop :=
  ∃ (enc : Sample X → Sample X × Fin (2^b))
    (dec : Sample X × Fin (2^b) → X → Bool),
    ∀ S, Realizable H S → (enc S).1 ⊆ S ∧ (enc S).1.card ≤ k ∧ Fits (dec (enc S)) S

noncomputable def pairRank (U : Sample X) (k : ℕ) (hU : U.card ≤ k) :
    (↥U.powerset × ↥U.powerset) ↪ Fin (2^(2*k)) := by
  classical
  have he : Fintype.card (↥U.powerset × ↥U.powerset) ≤ 2^(2*k) := by
    rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset, ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb he)

local instance powersetPairNonempty (U : Sample X) :
    Nonempty (↥U.powerset × ↥U.powerset) :=
  ⟨(⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩,
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩)⟩

theorem twoPart_side {H : Set (X → Bool)} {k : ℕ}
    (h : Combinatorial.TwoPartCompressible H k) : SideCompressible H k (2*k) := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  let make (S : Sample X) : Sample X × Fin (2^(2*k)) :=
    let P := enc S
    let U := P.1 ∪ P.2
    if hU : U.card ≤ k then
      (U,pairRank U k hU
        (⟨P.1,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
         ⟨P.2,Finset.mem_powerset.mpr Finset.subset_union_right⟩))
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  let read (Z : Sample X × Fin (2^(2*k))) : X → Bool :=
    if hU : Z.1.card ≤ k then
      let P := Function.invFun (pairRank Z.1 k hU) Z.2
      dec (P.1.val,P.2.val)
    else fun _ => false
  refine ⟨make,read,?_⟩
  intro S hS
  obtain ⟨h1,h2,hk,hfit⟩ := hok S hS
  let P := enc S
  let U := P.1 ∪ P.2
  have hU : U.card ≤ k := (Finset.card_union_le _ _).trans hk
  let p : ↥U.powerset × ↥U.powerset :=
    (⟨P.1,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
     ⟨P.2,Finset.mem_powerset.mpr Finset.subset_union_right⟩)
  have hm : make S = (U,pairRank U k hU p) := by simp [make,P,U,p,hU]
  have hread : read (make S) = dec (enc S) := by
    rw [hm]
    dsimp only [read]
    rw [dite_eq_left hU]
    rw [Function.leftInverse_invFun (pairRank U k hU).injective p]
  rw [hm]
  refine ⟨Finset.union_subset h1 h2,hU,?_⟩
  rw [← hm,hread]
  exact hfit

/-- An empty auxiliary alphabet budget carries no information. -/
theorem zeroBits {H : Set (X → Bool)} {k : ℕ}
    (h : SideCompressible H k 0) : Compressible H k := by
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun S => (enc S).1, fun U => dec (U,⟨0,by decide⟩),?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨hsub,hcard,?_⟩
  have he : (enc S).2 = (⟨0,by decide⟩ : Fin (2^0)) := by
    apply Fin.ext
    have hh := (enc S).2.isLt
    norm_num at hh
    omega
  have hp : ((enc S).1, (⟨0,by decide⟩ : Fin (2^0))) = enc S := by
    rw [← he]
  simpa only [hp] using hfit

def BitElimination : Prop :=
  ∀ (X : Type u) (H : Set (X → Bool)) (k b : ℕ),
    0 < k+b → SideCompressible H k b → Compressible H (9*k+3*b+3)

def QuadraticWithBits : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ), 0 < d → VCAtMost H d →
    ∃ k b : ℕ, k+b ≤ C*d*d ∧ SideCompressible H k b

def QuadraticNoBits : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ), VCAtMost H d →
    Compressible H (C*d*d)

theorem compressible_mono {H : Set (X → Bool)} {k l : ℕ}
    (h : Compressible H k) (hkl : k ≤ l) : Compressible H l := by
  obtain ⟨e,r,hh⟩ := h
  exact ⟨e,r,fun S hs => ⟨(hh S hs).1,(hh S hs).2.1.trans hkl,(hh S hs).2.2⟩⟩

theorem eliminate_all (hbits : BitElimination.{u}) {H : Set (X → Bool)} {k b : ℕ}
    (h : SideCompressible H k b) : Compressible H (9*k+3*b+3) := by
  by_cases hp : 0 < k+b
  · exact hbits X H k b hp h
  · have hb : b = 0 := by omega
    subst b
    exact compressible_mono (zeroBits h) (by omega)

theorem quadratic_bridge (hli : QuadraticWithBits.{u}) (hbits : BitElimination.{u}) :
    QuadraticNoBits.{u} := by
  obtain ⟨C,hC⟩ := hli
  refine ⟨9*C+3,?_⟩
  intro X H d hd
  by_cases h0 : d=0
  · subst d
    simpa using compress_zero hd
  obtain ⟨k,b,hkb,hs⟩ := hC X H d (Nat.pos_of_ne_zero h0) hd
  apply compressible_mono (eliminate_all hbits hs)
  have ht : 9*k+3*b+3 ≤ 9*(C*d*d)+3 := by omega
  have hdd : 1 ≤ d*d := Nat.mul_pos (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h0)
  calc
    9*k+3*b+3 ≤ 9*(C*d*d)+3 := ht
    _ ≤ 9*(C*d*d)+3*(d*d) := by omega
    _ = (9*C+3)*d*d := by ring

theorem seed_bridge {H : Set (X → Bool)} {r t : ℕ} (hbits : BitElimination.{u})
    (h : Combinatorial.UniformSeedMass H r t) :
    Compressible H (15*(r+t)+3) := by
  have hs := twoPart_side (Combinatorial.two_part_of_seed_mass h)
  have ht := eliminate_all hbits hs
  exact compressible_mono ht (by omega)

#print axioms twoPart_side
#print axioms zeroBits
#print axioms quadratic_bridge
#print axioms seed_bridge
end SampleCompression.SideInformation