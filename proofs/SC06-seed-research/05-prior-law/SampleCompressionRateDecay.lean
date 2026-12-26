import SampleCompressionRateTraining

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {S R T : Sample X} {μ : X × Bool → ℝ}
  {q : Kernel X} {a z c : ℝ}

def agreeMass (S : Sample X) (μ : X × Bool → ℝ) (f : X → Bool) :=
  ∑ x ∈ S, if f x.1 = x.2 then μ x else 0

structure Weights (S : Sample X) (μ : X × Bool → ℝ) : Prop where
  nonneg : ∀ x ∈ S, 0 ≤ μ x
  total : ∑ x ∈ S, μ x = 1

structure Restricted (S : Sample X) (μ : X × Bool → ℝ) (a c : ℝ)
    (q : Kernel X) : Prop where
  nonneg : ∀ T f, 0 ≤ q T f
  total : ∀ T, ∑ f, q T f ≤ c
  support : ∀ T f, q T f = 0 ∨ agreeMass S μ f ≤ a

def advance (S : Sample X) (μ : X × Bool → ℝ) (a z : ℝ)
    (q : Kernel X) : Kernel X :=
  fun T f => a * q T f + z * ∑ x ∈ S, μ x * q (insert x T) f

theorem Restricted.next (h : Restricted S μ a c q) (w : Weights S μ)
    (ha : 0 ≤ a) (hz : 0 ≤ z) : Restricted S μ a ((a+z)*c) (advance S μ a z q) := by
  constructor
  · intro T f
    exact add_nonneg (mul_nonneg ha (h.nonneg _ _)) (mul_nonneg hz
      (Finset.sum_nonneg fun x hx => mul_nonneg (w.nonneg x hx) (h.nonneg _ _)))
  · intro T
    unfold advance
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm,add_mul]
    apply add_le_add (mul_le_mul_of_nonneg_left (h.total _) ha)
    apply mul_le_mul_of_nonneg_left _ hz
    calc
      _ ≤ ∑ x ∈ S, μ x * c := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h.total _) (w.nonneg x hx)
      _ = _ := by rw [← Finset.sum_mul,w.total,one_mul]
  · intro T f
    by_cases hh : agreeMass S μ f ≤ a
    · exact Or.inr hh
    have no (U : Sample X) : q U f = 0 := (h.support U f).resolve_right hh
    exact Or.inl (by simp [advance,no])

lemma limited_agreement (h : Restricted S μ a c q) (T R : Sample X) :
    ∑ x ∈ S, μ x * survives q T (insert x R) ≤ a * survives q T R := by
  unfold survives
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun f _ => ?_
  have eq (x : X × Bool) : Fits f (insert x R) ↔ f x.1 = x.2 ∧ Fits f R := by
    refine ⟨fun hh => ⟨hh _ _ (Finset.mem_insert_self x R),
      fun u b hb => hh u b (Finset.mem_insert_of_mem hb)⟩,?_⟩
    rintro ⟨h1,h2⟩ u b hb
    rcases Finset.mem_insert.mp hb with e | e
    · subst x
      exact h1
    exact h2 u b e
  by_cases fits : Fits f R
  · simp only [eq,fits,and_true,ite_true]
    have lhs (x : X × Bool) :
        μ x * (if f x.1 = x.2 then q T f else 0) =
        (if f x.1 = x.2 then μ x else 0) * q T f := by split <;> simp
    simp_rw [lhs]
    rw [← Finset.sum_mul]
    rcases h.support T f with r | r
    · simp [r]
    · exact mul_le_mul_of_nonneg_right r (h.nonneg T f)
  · simp [eq,fits]

#print axioms Restricted.next
#print axioms limited_agreement

end
end SampleCompression.SeedResearch.Rate
