import SampleCompressionRateBalance

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

/-! Multiplicative voting loss. A mistaken prediction has loss at
least one even after averaging over all partitions. -/
variable {A : Type} [Fintype A] [Nonempty A] {L : ℕ}

def penalty (a b : Bool) : ℚ := if a = b then 1/2 else 2

lemma penalty_le (g : A → Bool) (b : Bool) (h : 3/4 ≤ avg (fun u => bit (g u = b))) :
    avg (fun u => penalty (g u) b) ≤ 7/8 := by
  have eq := avg_congr (fun u : A =>
    show penalty (g u) b + 3/2 * bit (g u = b) = 2 by
      by_cases t : g u = b <;> norm_num [penalty,bit,t])
  rw [avg_add,avg_mul,avg_const] at eq
  linarith

def charge (g : Fin L → Bool) (b : Bool) : ℚ := ∏ i, penalty (g i) b

lemma charge_nonneg (g : Fin L → Bool) (b : Bool) : 0 ≤ charge g b :=
  Finset.prod_nonneg fun _ _ => by unfold penalty; split <;> norm_num

lemma both (g : Fin L → Bool) : 2 ≤ charge g true + charge g false := by
  have eq : charge g true * charge g false = 1 := by
    unfold charge
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases g i <;> norm_num [penalty]
  have p := charge_nonneg g true
  have q := charge_nonneg g false
  nlinarith [sq_nonneg (charge g true - charge g false)]

def verdict (v : A → Fin L → Bool) : Bool :=
  decide (avg (fun a => charge (v a) true) ≤ avg (fun a => charge (v a) false))

lemma debt (v : A → Fin L → Bool) (b : Bool) :
    bit (verdict v ≠ b) ≤ avg (fun a => charge (v a) b) := by
  have h := (avg_const (A := A) 2).symm.le.trans (avg_le (fun a => both (v a)))
  rw [avg_add] at h
  by_cases ok : verdict v = b
  · simp only [ok,ne_eq,not_true_eq_false,bit_false]
    exact avg_nonneg fun a => charge_nonneg _ _
  rw [show bit (verdict v ≠ b) = 1 by simp [bit,ok]]
  cases b <;> simp [verdict] at ok <;> linarith

#print axioms debt

end Resampling

end
end SampleCompression.SeedResearch.Rate
