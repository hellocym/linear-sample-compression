import SampleCompressionAdaptivePool
import SampleCompressionHalvingFinite

/-! SC06-E: disjoint recursive seed composition. The recursive encoder sees
only the remainder, so one membership bit per retained point suffices. -/
namespace SampleCompression.DimensionHalving
open SampleCompression.SideInformation
open SampleCompression.SeedResearch
open SampleCompression.Compactness
universe u
variable {X : Type u}

noncomputable def singleMarkedRank (U : Sample X) (k b : ℕ) (hU : U.card ≤ k) :
    (↥U.powerset × Fin (2^b)) ↪ Fin (2^(k+b)) := by
  classical
  have he : Fintype.card (↥U.powerset × Fin (2^b)) ≤ 2^(k+b) := by
    rw [Fintype.card_prod,Fintype.card_coe,Finset.card_powerset,Fintype.card_fin,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hU b)
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb he)

local instance singleMarkedNonempty (U : Sample X) (b : ℕ) :
    Nonempty (↥U.powerset × Fin (2^b)) :=
  ⟨(⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩,⟨0,Nat.pow_pos (by decide)⟩)⟩

theorem compose_remainder_side {H : Set (X → Bool)} {r k b : ℕ}
    (pool : Sample X → Set (X → Bool))
    (hseed : ∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S)
    (hpool : ∀ K, SideCompressible (pool K) k b) :
    SideCompressible H (r+k) (r+k+b) := by
  classical
  choose enc dec hok using hpool
  let seed (S : Sample X) : Sample X :=
    if hS : Realizable H S then Classical.choose (hseed S hS) else ∅
  let make (S : Sample X) : Sample X × Fin (2^(r+k+b)) :=
    let K := seed S
    let Q := enc K (S \ K)
    let U := K ∪ Q.1
    if hU : U.card ≤ r+k then
      (U,singleMarkedRank U (r+k) b hU
        (⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩,Q.2))
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  let read (Z : Sample X × Fin (2^(r+k+b))) : X → Bool :=
    if hU : Z.1.card ≤ r+k then
      let P := Function.invFun (singleMarkedRank Z.1 (r+k) b hU) Z.2
      writeKey (dec P.1.val (Z.1 \ P.1.val,P.2)) P.1.val
    else fun _ => false
  refine ⟨make,read,?_⟩
  intro S hS
  let K := seed S
  let Q := enc K (S \ K)
  let U := K ∪ Q.1
  have hK : K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S := by
    simpa only [K,seed,dite_eq_left hS] using Classical.choose_spec (hseed S hS)
  obtain ⟨g,hg,hgfit⟩ := hK.2.2
  have hrem : Realizable (pool K) (S \ K) :=
    ⟨g,hg,fun x y hxy => hgfit x y (Finset.mem_sdiff.mp hxy).1⟩
  obtain ⟨hqsub,hqcard,hqfit⟩ := hok K (S \ K) hrem
  have hU : U.card ≤ r+k :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hK.2.1 hqcard)
  have hdiff : U \ K = Q.1 := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpU,hpK⟩ := Finset.mem_sdiff.mp hp
      exact (Finset.mem_union.mp hpU).resolve_left hpK
    · intro hp
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp,(Finset.mem_sdiff.mp (hqsub hp)).2⟩
  let p : ↥U.powerset × Fin (2^b) :=
    (⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩,Q.2)
  have hm : make S = (U,singleMarkedRank U (r+k) b hU p) := by
    simp [make,K,Q,U,p,hU]
  have hread : read (make S) = writeKey (dec K Q) K := by
    rw [hm]
    dsimp only [read]
    rw [dite_eq_left hU]
    rw [Function.leftInverse_invFun (singleMarkedRank U (r+k) b hU).injective p]
    change writeKey (dec K (U \ K,Q.2)) K = _
    rw [hdiff]
  rw [hm]
  refine ⟨Finset.union_subset hK.1 (hqsub.trans Finset.sdiff_subset),hU,?_⟩
  rw [← hm,hread]
  exact override_fits hS hK.1 hqfit

/-- Improved geometric budget: at most 2(A+1)d points and 4(A+1)d bits. -/
theorem local_halving_remainder_budget (A : ℕ)
    (hA : ∀ (G : Set (X → Bool)) (d : ℕ),
      1 < d → VCAtMost G d → ReduceBySeed G (A*d) (d/2))
    (d : ℕ) (H : Set (X → Bool)) (hd : VCAtMost H d) :
    SideCompressible H (2*(A+1)*d) (4*(A+1)*d) := by
  let a := A+1
  have main : ∀ (n : ℕ) (G : Set (X → Bool)), VCAtMost G n →
      SideCompressible G (2*a*n) (4*a*n) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro G hg
      by_cases hz : d=0
      · subst d
        simpa only [Nat.mul_zero] using side_of_compressible (compress_zero hg)
      by_cases hone : d=1
      · subst d
        have h1 : 1 ≤ 2*a*1 := by dsimp [a]; omega
        exact side_mono (side_of_compressible (VCOne.compress_one hg)) h1 (Nat.zero_le _)
      have htwo : 1 < d := by omega
      have hlt : d/2 < d := by omega
      obtain ⟨pool,hvc,hseed⟩ := hA G d htwo hg
      have hpool : ∀ K, SideCompressible (pool K) (2*a*(d/2)) (4*a*(d/2)) :=
        fun K => ih (d/2) hlt (pool K) (hvc K)
      have hs := compose_remainder_side pool hseed hpool
      have hhalf : 2*(d/2) ≤ d := by omega
      have ha : A ≤ a := by simp [a]
      have hr : A*d ≤ a*d := Nat.mul_le_mul_right d ha
      have hk : 2*a*(d/2) ≤ a*d := calc
        2*a*(d/2) = a*(2*(d/2)) := by ring
        _ ≤ a*d := Nat.mul_le_mul_left a hhalf
      have hsum : A*d+2*a*(d/2) ≤ 2*a*d := calc
        _ ≤ a*d+a*d := Nat.add_le_add hr hk
        _ = _ := by ring
      have hb : 4*a*(d/2) ≤ 2*a*d := calc
        4*a*(d/2) = (2*a)*(2*(d/2)) := by ring
        _ ≤ (2*a)*d := Nat.mul_le_mul_left (2*a) hhalf
      have hbits : A*d+2*a*(d/2)+4*a*(d/2) ≤ 4*a*d := calc
        _ ≤ 2*a*d+2*a*d := Nat.add_le_add hsum hb
        _ = _ := by ring
      exact side_mono hs hsum hbits
  exact main d H hd

/-- SC05 is now an actual theorem; the only assumption left in this
implication is the finite halving construction itself. -/
theorem linear_of_finite_halving_remainder (hh : FiniteHalving.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := hh
  apply linear_iff_finite.mpr
  refine ⟨30*(A+1)+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa only [Nat.mul_zero] using compress_zero hd
  let a := A+1
  have hs := local_halving_remainder_budget A (hA X hX) d H hd
  have ht := eliminate_all SampleCompression.FiniteTransport.bit_elimination hs
  apply compressible_mono ht
  have hh : 1 ≤ d := by omega
  calc
    9*(2*(A+1)*d)+3*(4*(A+1)*d)+3 = 30*a*d+3 := by dsimp [a]; ring
    _ ≤ 30*a*d+3*d := by omega
    _ = (30*(A+1)+3)*d := by dsimp [a]; ring

theorem linear_iff_finite_halving_verified :
    LinearSampleCompression.{u} ↔ FiniteHalving.{u} :=
  ⟨finite_halving_of_linear,linear_of_finite_halving_remainder⟩

#print axioms compose_remainder_side
#print axioms local_halving_remainder_budget
#print axioms linear_of_finite_halving_remainder
#print axioms linear_iff_finite_halving_verified
end SampleCompression.DimensionHalving

