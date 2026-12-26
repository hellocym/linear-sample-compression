import SampleCompressionRateBound

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! A finite minimax lemma via least squared shortfall. -/
variable {I J : Type} [Fintype I] [Fintype J]

def simplex (J : Type) [Fintype J] := {p : J → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

lemma simplex_compact : IsCompact (simplex J) := by
  have eq : simplex J = (⋂ j, {p : J → ℝ | 0 ≤ p j}) ∩ {p | ∑ j, p j = 1} := by
    ext
    simp [simplex]
  have closed : IsClosed (simplex J) := by
    rw [eq]
    exact (isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : J → ℝ)) (b := fun _ => 1)) closed
  intro p hp
  refine ⟨hp.1,fun j => ?_⟩
  exact le_trans (Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ j)) hp.2.le

def lack (x : ℝ) := max 0 (-x)

lemma least_loss {Y : Type} [TopologicalSpace Y] {D : Set Y} (v : Y → I → ℝ)
    (con : ∀ i, Continuous (fun y => v y i))
    (compact : IsCompact D) (ne : D.Nonempty)
    (move : ∀ p ∈ D, ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ z : I → ℝ, 0 ≤ ∑ i, w i*z i ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
        ∃ q ∈ D, ∀ i, v q i = a*v p i + b*z i) :
    ∃ p ∈ D, ∀ i, 0 ≤ v p i := by
  let loss := fun y => ∑ i, lack (v y i)^2
  have hc : Continuous loss := by unfold loss lack; fun_prop
  obtain ⟨p,hp,hmin⟩ := compact.exists_isMinOn ne hc.continuousOn
  refine ⟨p,hp,fun j => ?_⟩
  by_contra! bad
  let w := fun i => lack (v p i)
  obtain ⟨z,hz,path⟩ := move p hp w (fun i => le_max_left _ _)
  let A := ∑ i, w i^2
  let B := ∑ i, z i^2
  have hA : 0 < A := by
    have hw : 0 < w j := lt_of_lt_of_le (neg_pos.mpr bad) (le_max_right _ _)
    exact lt_of_lt_of_le (pow_pos hw 2) (Finset.single_le_sum
      (f := fun i => w i^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  let a := B/(A+B)
  let b := A/(A+B)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨q,hq,line⟩ := path a b ha hb (by unfold a b; field_simp; ring)
  have term (i : I) :
      lack (v q i)^2 ≤ a^2*w i^2 + b^2*z i^2 - 2*a*b*(w i*z i) := by
    have eq : a^2*w i^2 + b^2*z i^2 - 2*a*b*(w i*z i) = (a*w i-b*z i)^2 := by ring
    rw [eq,line,lack]
    rcases le_total (-(a*v p i + b*z i)) 0 with h|h
    · rw [max_eq_left h,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_right h]
      apply pow_le_pow_left₀ h
      have h1 : -(v p i) ≤ w i := le_max_right _ _
      linarith [mul_le_mul_of_nonneg_left h1 ha]
  have aux := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at aux
  have bound : A ≤ a^2*A+b^2*B := le_trans (hmin hq)
    (aux.trans (sub_le_self _ (mul_nonneg (by positivity) hz)))
  have ht : 0 < A+B := by positivity
  have eq : a^2*A+b^2*B = A*B/(A+B) := by unfold a b; field_simp; ring
  rw [eq] at bound
  nlinarith [(le_div_iff₀ ht).mp bound]

#print axioms least_loss

end
end SampleCompression.SeedResearch.Rate
