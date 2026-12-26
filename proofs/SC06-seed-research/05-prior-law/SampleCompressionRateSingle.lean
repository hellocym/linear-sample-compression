import SampleCompressionRateIteration

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Upper bound a joint decoder's reward under independent input
weights. Each block of the output can depend on the entire message. -/
variable {I J F : Type} [Fintype I] [Fintype J] [Fintype F] [Nonempty F] {n : ℕ}

lemma product_sum (v : J → ℝ) :
    (∑ j, v j)^n = ∑ U : Fin n → J, ∏ i, v (U i) := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (κ := fun _ : Fin n => J) (fun _ j => v j))

theorem variable_bill (P : I → J → F → ℝ) (np : ∀ i j f, 0 ≤ P i j f)
    (w : I → ℝ) (nw : ∀ i, 0 ≤ w i)
    (d : (Fin n → J) → Fin n → F) (v : (Fin n → I) → ℝ)
    (ok : ∀ A : Fin n → I, v A ≤ ∑ U : Fin n → J, ∏ i, P (A i) (U i) (d U i)) :
    ∃ g : J → F, (∑ A : Fin n → I, (∏ i, w (A i))*v A) ≤ (∑ i, w i * ∑ j, P i j (g j))^n := by
  let bill := fun j f => ∑ i, w i*P i j f
  have pick (j : J) := Finset.exists_max_image Finset.univ (bill j) Finset.univ_nonempty
  choose g _ best using pick
  refine ⟨g,?_⟩
  have eq : (∑ i, w i * ∑ j, P i j (g j)) = ∑ j, bill j (g j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [eq,product_sum]
  calc
    _ ≤ ∑ A : Fin n → I, (∏ i, w (A i)) *
        ∑ U : Fin n → J, ∏ i, P (A i) (U i) (d U i) :=
      Finset.sum_le_sum fun A _ =>
        mul_le_mul_of_nonneg_left (ok A) (Finset.prod_nonneg fun _ _ => nw _)
    _ = ∑ U : Fin n → J, ∏ i, bill (U i) (d U i) := by
      simp_rw [Finset.mul_sum,← Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun U _ =>
        (Fintype.prod_sum (κ := fun _ : Fin n => I)
          (fun i a => w a*P a (U i) (d U i))).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro U _
      apply Finset.prod_le_prod₀
      · exact fun i _ => Finset.sum_nonneg fun a _ => mul_nonneg (nw a) (np _ _ _)
      · exact fun i _ => best (U i) (d U i) (Finset.mem_univ _)

theorem joint_bill (P : I → J → F → ℝ) (np : ∀ i j f, 0 ≤ P i j f)
    (w : I → ℝ) (nw : ∀ i, 0 ≤ w i)
    (d : (Fin n → J) → Fin n → F) (v : ℝ)
    (ok : ∀ A : Fin n → I, v ≤ ∑ U : Fin n → J, ∏ i, P (A i) (U i) (d U i)) :
    ∃ g : J → F, v*(∑ i, w i)^n ≤ (∑ i, w i * ∑ j, P i j (g j))^n := by
  rw [product_sum,mul_comm,Finset.sum_mul]
  exact variable_bill P np w nw d (fun _ => v) ok

#print axioms variable_bill
#print axioms joint_bill

end
end SampleCompression.SeedResearch.Rate
