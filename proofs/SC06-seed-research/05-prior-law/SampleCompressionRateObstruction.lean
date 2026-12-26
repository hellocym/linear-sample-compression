import SampleCompressionRateRows

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Success on a product distribution, even allowing the encoder to
select its best available key after seeing the decoder's whole table. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {n a : ℕ} {z : ℝ}

def Served (a : ℕ) (d : Table (Fin n × X)) (A : Fin n → Cases H) : Prop :=
  ∃ U : Fin n → Sample X, (∑ i, (U i).card) ≤ a ∧
    ∀ i, U i ⊆ (A i).val ∧ Fits (readout d U i) (A i).val

def success (w : Cases H → ℝ) (a : ℕ) (d : Table (Fin n × X)) :=
  ∑ A : Fin n → Cases H, (∏ i, w (A i)) * if Served a d A then (1:ℝ) else 0

def bill (z : ℝ) (w : Cases H → ℝ) (f : Table X) :=
  ∑ i, w i * ∑ T, prize z i.val T (f T)

lemma bill_nonneg (hz : 0 ≤ z) {w : Cases H → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : Table X) : 0 ≤ bill z w f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
    (Finset.sum_nonneg fun _ _ => prize_nonneg hz _ _ _)

theorem success_bound (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {w : Cases H → ℝ} (hw : ∀ i, 0 ≤ w i) (d : Table (Fin n × X)) (a : ℕ) :
    ∃ f : Table X, success w a d * z^a ≤ bill z w f ^ n := by
  unfold success bill
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  apply variable_bill (fun i : Cases H => prize z i.val) (fun _ => prize_nonneg hz _)
    w hw (readout d)
  intro A
  by_cases s : Served a d A
  · rw [ite_eq_left s,one_mul]
    obtain ⟨U,le,ok⟩ := s
    apply le_trans _ (Finset.single_le_sum
      (f := fun V : Fin n → Sample X => ∏ i, prize z (A i).val (V i) (readout d V i))
      (fun _ _ => Finset.prod_nonneg fun _ _ => prize_nonneg hz _ _ _) (Finset.mem_univ U))
    refine le_trans (pow_le_pow_of_le_one hz hz1 le) ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact le_of_eq (Finset.prod_congr rfl fun i _ => (ite_eq_left (ok i)).symm)
  rw [ite_eq_right s,zero_mul]
  exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => prize_nonneg hz _ _ _

#print axioms success_bound

end
end SampleCompression.SeedResearch.Rate
