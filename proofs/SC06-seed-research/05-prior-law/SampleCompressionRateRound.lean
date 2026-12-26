import SampleCompressionRateSelect

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Sum the failure probabilities over all nonempty samples by size.
The dependence on the domain enters only here. -/
variable {X : Type} [Fintype X] {k b : ℕ}

lemma volume {A : Type} (D : Finset A) {p : ℝ} (hp : 0 ≤ p) (hs : D.card*p ≤ 1/4) :
    ∑ S ∈ D.powerset, p^S.card < 2 := by
  rw [pow_sum]
  calc
    _ ≤ Real.exp p ^ D.card := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ ≤ Real.exp (1/4) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hs
    _ < 2 := lt_of_le_of_lt (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)) (by norm_num)

lemma tiny (hn : Fintype.card X ≤ 2^(2^b : ℕ)) :
    (Fintype.card (X × Bool) : ℝ) * Real.exp (-((2:ℝ)^(b+4))) ≤ 1/4 := by
  have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : (8:ℝ) * Fintype.card X ≤ Real.exp (2^(b+4)) := by
    calc
      _ ≤ (2:ℝ)^(2^b+3 : ℕ) := by
        rw [pow_add]
        have h : (Fintype.card X : ℝ) ≤ 2^(2^b : ℕ) := by exact_mod_cast hn
        linarith
      _ ≤ (Real.exp 1)^(2^b+3 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp,pow_add]
        push_cast
        have : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
        linarith
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    Fintype.card_prod,Fintype.card_bool]
  push_cast
  linarith

theorem round (q : Sample X → Law X) (B : Finset (Sample X))
    (hn : Fintype.card X ≤ 2^(2^b : ℕ))
    (ne : ∅ ∉ B) (big : ∀ S ∈ B, (S.card:ℝ)*2^(b+4) ≤ score q S k) :
    ∃ d : Table X, ∀ S ∈ B, ∃ U ∈ S.powersetCard k, Fits (d U) S := by
  let D := (Finset.univ : Finset (X × Bool))
  let p := Real.exp (-((2:ℝ)^(b+4)))
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hs : D.card*p ≤ 1/4 := by
    unfold D p
    rw [Finset.card_univ]
    exact tiny hn
  have le : insert ∅ B ⊆ D.powerset := fun T _ =>
    Finset.mem_powerset.mpr (Finset.subset_univ _)
  have aux := lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg le
    (fun T _ _ => pow_nonneg hp T.card)) (volume D hp hs)
  rw [Finset.sum_insert ne,Finset.card_empty,pow_zero] at aux
  apply select_table q
  apply lt_of_le_of_lt _ (show ∑ T ∈ B, p^T.card < 1 by linarith)
  apply Finset.sum_le_sum
  intro S hS
  unfold p
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg]
  exact neg_le_neg (big S hS)

#print axioms round

end
end SampleCompression.SeedResearch.Rate
