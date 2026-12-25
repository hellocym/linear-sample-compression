import SampleCompressionCompactness
import SampleCompressionDimensionHalving

/-! Finite-domain version of the recursive dimension-halving target.
Once side information can be eliminated, this is equivalent to the original
linear conjecture. The halving premise remains unproved. -/

namespace SampleCompression.DimensionHalving
open SampleCompression.SideInformation
open SampleCompression.Compactness
universe u
variable {X : Type u}

/-- A halving rule confined to finite domains is enough for the original
arbitrary-domain conjecture, by the previously verified compactness theorem. -/
def FiniteHalving : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    1 < d → VCAtMost H d → ReduceBySeed H (A*d) (d/2)

theorem local_halving_side_budget (A : ℕ)
    (hA : ∀ (G : Set (X → Bool)) (d : ℕ),
      1 < d → VCAtMost G d → ReduceBySeed G (A*d) (d/2))
    (d : ℕ) (H : Set (X → Bool)) (hd : VCAtMost H d) :
    SideCompressible H (2*(A+1)*d) (8*(A+1)*d) := by
  let a := A+1
  have main : ∀ (n : ℕ) (G : Set (X → Bool)), VCAtMost G n →
      SideCompressible G (2*a*n) (8*a*n) := by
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
      have hpool : ∀ K, SideCompressible (pool K) (2*a*(d/2)) (8*a*(d/2)) :=
        fun K => ih (d/2) hlt (pool K) (hvc K)
      have hs := compose_side pool hseed hpool
      have hhalf : 2*(d/2) ≤ d := by omega
      have ha : A ≤ a := by simp [a]
      have hr : A*d ≤ a*d := Nat.mul_le_mul_right d ha
      have hk : 2*a*(d/2) ≤ a*d := calc
        2*a*(d/2) = a*(2*(d/2)) := by ring
        _ ≤ a*d := Nat.mul_le_mul_left a hhalf
      have hsum : A*d+2*a*(d/2) ≤ 2*a*d := calc
        _ ≤ a*d+a*d := Nat.add_le_add hr hk
        _ = _ := by ring
      have hb : 8*a*(d/2) ≤ 4*a*d := calc
        8*a*(d/2) = (4*a)*(2*(d/2)) := by ring
        _ ≤ (4*a)*d := Nat.mul_le_mul_left (4*a) hhalf
      have hmark : 2*(A*d+2*a*(d/2)) ≤ 4*a*d := calc
        _ ≤ 2*(2*a*d) := Nat.mul_le_mul_left 2 hsum
        _ = _ := by ring
      have hbits : 2*(A*d+2*a*(d/2))+8*a*(d/2) ≤ 8*a*d := calc
        _ ≤ 4*a*d+4*a*d := Nat.add_le_add hmark hb
        _ = _ := by ring
      exact side_mono hs hsum hbits
  exact main d H hd

/-- Conditional on genuine bit-elimination, the bound has an explicit constant:
the finite-domain halving coefficient A gives (42(A+1)+3)*d. -/
theorem linear_of_finite_halving (hh : FiniteHalving.{u}) (hbits : BitElimination.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := hh
  apply linear_iff_finite.mpr
  refine ⟨42*(A+1)+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa only [Nat.mul_zero] using compress_zero hd
  let a := A+1
  have hs := local_halving_side_budget A (hA X hX) d H hd
  have ht := eliminate_all hbits hs
  apply compressible_mono ht
  have hh : 1 ≤ d := by omega
  calc
    9*(2*(A+1)*d)+3*(8*(A+1)*d)+3 = 42*a*d+3 := by dsimp [a]; ring
    _ ≤ 42*a*d+3*d := by omega
    _ = (42*(A+1)+3)*d := by dsimp [a]; ring

/-- Conversely, a linear no-bits scheme itself selects a singleton decoder
class. Thus finite halving is a structurally different but not logically
weaker target once bit elimination is available. -/
theorem finite_halving_of_linear (h : LinearSampleCompression.{u}) :
    FiniteHalving.{u} := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro X _ H d _ hd
  obtain ⟨enc,dec,hok⟩ := hC X H d hd
  refine ⟨fun K => {dec K}, ?_,?_⟩
  · intro K A hA
    exact (singleton_vc_zero (dec K) A hA).trans (Nat.zero_le _)
  · intro S hs
    obtain ⟨hsub,hcard,hfit⟩ := hok S hs
    exact ⟨enc S,hsub,hcard,dec (enc S),rfl,hfit⟩

theorem linear_iff_finite_halving (hbits : BitElimination.{u}) :
    LinearSampleCompression.{u} ↔ FiniteHalving.{u} :=
  ⟨finite_halving_of_linear,fun h => linear_of_finite_halving h hbits⟩

#print axioms local_halving_side_budget
#print axioms linear_of_finite_halving
#print axioms linear_iff_finite_halving
end SampleCompression.DimensionHalving
