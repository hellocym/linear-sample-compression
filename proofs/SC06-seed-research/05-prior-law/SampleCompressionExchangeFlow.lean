import SampleCompressionExchangeOrder
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A finite nonnegative transition matrix with constant row sum
has a stationary rational law. No convergence or irreducibility is required. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {A : Type} [Fintype A] [Nonempty A]

theorem stationary (P : A → A → ℚ) (c : ℚ) (hc : 0 ≤ c)
    (hp : ∀ i j, 0 ≤ P i j) (row : ∀ i, ∑ j, P i j = c) :
    ∃ w : A → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j, ∑ i, w i * P i j = c * w j := by
  let L : (A → ℚ) →ₗ[ℚ] (A → ℚ) :=
    { toFun := fun v j => (∑ i, v i * P i j) - c*v j
      map_add' := by
        intro u v
        ext j
        simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
        ring
      map_smul' := by
        intro a u
        ext j
        simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,RingHom.id_apply]
        ring }
  have total (v : A → ℚ) : ∑ j, ∑ i, v i * P i j = ∑ j, c * v j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum,row,mul_comm]
  have bad : ¬ Function.Surjective L := by
    intro h
    obtain ⟨u,hu⟩ := h (fun _ => 1)
    have hz : ∑ j, L u j = 0 := by
      change ∑ j, ((∑ i, u i * P i j) - c*u j) = 0
      rw [Finset.sum_sub_distrib,total,sub_self]
    rw [hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hz
    exact (by positivity : (Fintype.card A : ℚ) ≠ 0) hz
  have nad : ¬ Function.Injective L := fun h => bad (LinearMap.injective_iff_surjective.mp h)
  unfold Function.Injective at nad
  push Not at nad
  obtain ⟨a,b,hab,ne⟩ := nad
  let v := a-b
  have hv : L v = 0 := by rw [show v = a-b from rfl,map_sub,hab,sub_self]
  have le (j : A) : c*|v j| ≤ ∑ i, |v i| * P i j := by
    have h : (∑ i, v i * P i j) - c*v j = 0 := congrFun hv j
    have e (i : A) : |v i| * P i j = |v i*P i j| := by rw [abs_mul,abs_of_nonneg (hp i j)]
    rw [← abs_of_nonneg hc,← abs_mul,← sub_eq_zero.mp h]
    simp_rw [e]
    exact Finset.abs_sum_le_sum_abs _ _
  have eq := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp (total (fun i => |v i|)).symm
  have nz : v ≠ 0 := sub_ne_zero.mpr ne
  have ex : ∃ i, v i ≠ 0 := Function.ne_iff.mp nz
  obtain ⟨i,hi⟩ := ex
  let z := ∑ j, |v j|
  have pos : 0 < z := Finset.sum_pos' (fun _ _ => abs_nonneg _)
    ⟨i,Finset.mem_univ i,abs_pos.mpr hi⟩
  refine ⟨fun j => |v j|/z,fun _ => by positivity,?_,fun j => ?_⟩
  · simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← eq j (Finset.mem_univ j),mul_assoc]

#print axioms stationary

end SampleCompression.SeedResearch.Exchange
