import SampleCompressionRateExtend

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Finite decoder distributions. The hypothesis only uses discounts
at inverse squares. No large-sample limit is built into it. -/
variable {X : Type} [Fintype X]

structure Law (X : Type) [Fintype X] where
  prob : (X → Bool) → ℝ
  nonneg : ∀ f, 0 ≤ prob f
  total : ∑ f, prob f = 1

def Law.hit (q : Law X) (S : Sample X) : ℝ :=
  ∑ f : X → Bool, if Fits f S then q.prob f else 0

lemma Law.hit_pos (q : Law X) (S : Sample X) : 0 ≤ q.hit S := by
  apply Finset.sum_nonneg
  intro f _
  split
  · exact q.nonneg f
  · exact le_rfl

lemma Law.hit_le (q : Law X) (S : Sample X) : q.hit S ≤ 1 := by
  apply le_trans _ q.total.le
  exact Finset.sum_le_sum fun f _ => by split; exact le_rfl; exact q.nonneg f

def Covered (H : Set (X → Bool)) (r : ℕ) :=
  ∀ u : ℕ, 16 ≤ u → ∃ q : Sample X → Law X, ∀ S, Realizable H S →
    discount u^r ≤ ∑ T ∈ S.powerset, discount u^T.card*(q T).hit S

variable {I : Type}

def blend (B : Finset I) (v : I → ℝ) (hn : ∀ i, 0 ≤ v i)
    (hl : ∑ i ∈ B, v i ≤ 1) (q : I → Law X) (base : Law X) : Law X where
  prob f := (∑ i ∈ B, v i*(q i).prob f) + (1-∑ i ∈ B, v i)*base.prob f
  nonneg f := add_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hn i) ((q i).nonneg f)))
    (mul_nonneg (sub_nonneg.mpr hl) (base.nonneg f))
  total := by
    rw [Finset.sum_add_distrib,Finset.sum_comm,← Finset.mul_sum]
    simp_rw [← Finset.mul_sum, Law.total, mul_one]
    ring

lemma blend_hit (B : Finset I) (v : I → ℝ) (hn : ∀ i, 0 ≤ v i)
    (hl : ∑ i ∈ B, v i ≤ 1) (q : I → Law X) (base : Law X) (S : Sample X) :
    ∑ i ∈ B, v i*(q i).hit S ≤ (blend B v hn hl q base).hit S := by
  unfold Law.hit
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro f _
  by_cases hf : Fits f S
  · simp only [ite_eq_left hf, blend]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl) (base.nonneg f))
  · simp [hf]

def pad (q : Sample X → Law X) (U : Sample X) : Law X :=
  blend U.powerset (fun _ => ((2:ℝ)^U.card)⁻¹) (fun _ => by positivity)
    (by simp [Finset.card_powerset]) q (q ∅)

lemma pad_hit (q : Sample X → Law X) (U S : Sample X) :
    ((2:ℝ)^U.card)⁻¹ * (∑ T ∈ U.powerset, (q T).hit S) ≤ (pad q U).hit S := by
  rw [Finset.mul_sum]
  unfold pad
  exact blend_hit _ _ _ _ _ _ _

#print axioms pad_hit

end
end SampleCompression.SeedResearch.Rate
