import SampleCompressionRateCount

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Discard expensive terms of the discounted success polynomial. -/
variable {A : Type} {S : Finset A} {k r : ℕ} {u : ℝ}

def discount (u : ℝ) := ((4*u)^2)⁻¹

lemma disc_nonneg (u : ℝ) : 0 ≤ discount u := by unfold discount; positivity

lemma disc_small (hu : 16 ≤ u) : discount u ≤ u⁻¹ := by
  have h : 0 < u := by linarith
  unfold discount
  exact (inv_le_inv₀ (by positivity) h).mpr (by nlinarith)

lemma growth (hu : 16 ≤ u) (hm : (S.card : ℝ) ≤ 2*u*k) :
    (1+(2*u)⁻¹)^S.card ≤ (4:ℝ)^k := by
  have h : 0 < u := by linarith
  have he : Real.exp 1 ≤ 4 := by
    have w := Real.exp_bound_div_one_sub_of_interval
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num, Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_pos _).le w).trans (by norm_num)
  calc
    _ ≤ (Real.exp (2*u)⁻¹)^S.card := by
      rw [add_comm]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ ≤ (Real.exp 1)^k := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,mul_one,← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity : 0 < 2*u)).mpr (by linarith)
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _

lemma short_mass (hu : 16 ≤ u) (hm : (S.card : ℝ) ≤ 2*u*k) (hk : 4*r+1 ≤ k)
    (w : Finset A → ℝ) (hw : ∀ T, w T ≤ 1)
    (hh : discount u^r ≤ ∑ T ∈ S.powerset, discount u^T.card*w T) :
    discount u^r / 2 ≤ ∑ T ∈ S.powerset with T.card ≤ k, discount u^T.card*w T := by
  have h : 0 < u := by linarith
  let a := (8*u)⁻¹
  let p := (2*u)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have ha1 : a ≤ 1 := by unfold a; rw [inv_le_one₀ (by positivity)]; linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have step (T : Finset A) :
      discount u^T.card*w T ≤ (if T.card ≤ k then discount u^T.card*w T else 0) +
        a^k*p^T.card := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    next e =>
      have rel : discount u = a*p := by unfold discount a p; rw [← mul_inv]; ring_nf
      rw [zero_add,rel,mul_pow]
      exact (mul_le_of_le_one_right (by positivity) (hw T)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha ha1 (by omega)) (by positivity))
  have bound : a^k*(1+p)^S.card ≤ discount u^r/2 := by
    have hu1 : 1 ≤ 2*u := by linarith
    have ha4 : a*4 = (2*u)⁻¹ := by unfold a; field_simp; ring
    calc
      _ ≤ a^k*4^k := mul_le_mul_of_nonneg_left (growth hu hm) (by positivity)
      _ = ((2*u)⁻¹)^k := by rw [← mul_pow,ha4]
      _ ≤ ((2*u)⁻¹)^(4*r+1) :=
        pow_le_pow_of_le_one (by positivity) ((inv_le_one₀ (by positivity)).2 hu1) hk
      _ ≤ _ := by
        rw [pow_succ,pow_mul,div_eq_mul_inv]
        apply mul_le_mul _ _ (by positivity) (pow_nonneg (disc_nonneg _) _)
        · apply pow_le_pow_left₀ (by positivity)
          rw [inv_pow,discount]
          exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
            (by have hg : 4*u ≤ (2*u)^2 := by nlinarith
                rw [show (2*u)^4 = ((2*u)^2)^2 by ring]
                exact pow_le_pow_left₀ (by positivity) hg 2)
        · exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  have mass := hh.trans (Finset.sum_le_sum (s := S.powerset) fun T _ => step T)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,pow_sum,← Finset.sum_filter] at mass
  linarith

#print axioms short_mass

end
end SampleCompression.SeedResearch.Rate
