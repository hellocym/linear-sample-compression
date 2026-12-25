import SampleCompressionFiberDimensionObstruction

/-! SC06-S: bookkeeping for a constant-slack terminal entropy stage.
This is conditional arithmetic, not a new unconditional compression bound.
The terminal alternative and stopping lemma are Li's (2026), in the pinned
SC04 proof. Here the target parameter is a logarithmic scale l, with
terminal entropy cap <= A*d and fixed error room >= 1/A. -/
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

def SubquadraticBudget (d l : ℕ) : ℕ := d*(d/l+1)

theorem square_le_pow_two (l : ℕ) (hl : 4≤l) : l^2≤2^l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : 4≤l
    · have hh := ih h
      have ht : 4*l≤l*l := Nat.mul_le_mul_right l h
      have hsmall : 2*l+1≤l^2 := by rw [pow_two]; omega
      calc
        (l+1)^2 ≤ 2*l^2 := by nlinarith only [hsmall]
        _ ≤ 2*2^l := Nat.mul_le_mul_left _ hh
        _ = 2^(l+1) := by rw [pow_succ]; ring
    · have he : l=3 := by omega
      subst l
      decide

theorem log_square_le_dimension {d l : ℕ} (hl : 4≤l) (hd : 2^l≤d) : l^2≤d :=
  (square_le_pow_two l hl).trans hd

/-- Choose the number of terminal rounds and movement denominator so the
rounds exceed a linear entropy budget at constant error room, and their
total table cost is O(d*(d/l+1)). The gain per round is l/A and the
test/menu sizes are bounded respectively by A*D*l and A*D*l*l. -/
theorem constant_slack_terminal_budget {d l A : ℕ}
    (hl : 0<l) (hsq : l^2≤d) (hA : 0<A) :
    ∃ J D : ℕ, 0<D ∧ (J:ℝ)/D≤1/(A:ℝ) ∧
      (A:ℝ)*d < (J:ℝ)*((l:ℝ)/A) ∧
      J*(A*D*l)+A*D*l*l≤(2*A^6+A^4)*SubquadraticBudget d l := by
  let n := d/l+1
  let J := A^2*n
  let D := A*J
  have hn : 0<n := Nat.succ_pos _
  have hJ : 0<J := Nat.mul_pos (Nat.pow_pos hA) hn
  have hD : 0<D := Nat.mul_pos hA hJ
  have hdiv := Nat.div_add_mod d l
  have hmod := Nat.mod_lt d hl
  have he : n*l=l*(d/l)+l := by dsimp [n]; ring
  have hnl : d<n*l := by rw [he]; omega
  have hnl' : n*l≤d+l := by rw [he]; omega
  have hld : l≤d := (by simpa [pow_two] using Nat.mul_le_mul_left l (show 1≤l by omega) : l≤l^2).trans hsq
  have hnl2 : n*l≤2*d := by omega
  have hround : n^2*l≤2*d*n := by
    calc
      n^2*l = (n*l)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n hnl2
  have hfinish : n*l*l≤d*n := by
    calc
      n*l*l = l^2*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n hsq
  have ha : 0<(A:ℝ) := by exact_mod_cast hA
  have hj : 0<(J:ℝ) := by exact_mod_cast hJ
  refine ⟨J,D,hD,?_,?_,?_⟩
  · have he : (D:ℝ)=(A:ℝ)*J := by dsimp [D]; push_cast; rfl
    rw [he]
    apply le_of_eq
    field_simp [ha.ne',hj.ne']
  · have he : (J:ℝ)*((l:ℝ)/A)=(A:ℝ)*((n:ℝ)*l) := by
      dsimp [J]
      push_cast
      field_simp [ha.ne']
    rw [he]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hnl) ha
  · calc
      _ = A^6*(n^2*l)+A^4*(n*l*l) := by dsimp [D,J]; ring
      _ ≤ A^6*(2*d*n)+A^4*(d*n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hround) (Nat.mul_le_mul_left _ hfinish)
      _ = (2*A^6+A^4)*SubquadraticBudget d l := by dsimp [SubquadraticBudget,n]; ring

/-- With l around log d, a linear-times-log KL radius is absorbed by
the same subquadratic budget as the seed. This is the existing prior
interface with the explicit weaker asymptotic target. -/
theorem compressible_of_subquadratic_prior {H : Set (X → Bool)} {d l A r B : ℕ}
    (hl : 0<l) (hsq : l^2≤d)
    (hr : r≤A*SubquadraticBudget d l) (hB : B≤A*d*l)
    (hp : PriorSeedPool H r B) :
    Compressible H (105*A*SubquadraticBudget d l+3) := by
  have hld : l≤d/l := (Nat.le_div_iff_mul_le hl).mpr (by simpa [pow_two] using hsq)
  have hb : B≤A*SubquadraticBudget d l := by
    apply hB.trans
    unfold SubquadraticBudget
    calc
      A*d*l ≤ A*d*(d/l+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  apply compressible_mono (compressible_of_prior_pool hp)
  calc
    _ ≤ 15*(A*SubquadraticBudget d l+6*(A*SubquadraticBudget d l))+3 := by omega
    _ = _ := by ring

#print axioms constant_slack_terminal_budget
#print axioms compressible_of_subquadratic_prior
end SampleCompression.SeedResearch
