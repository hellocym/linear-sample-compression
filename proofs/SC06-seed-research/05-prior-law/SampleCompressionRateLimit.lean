import SampleCompressionRateProfile

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem finite_game [Nonempty J] (P : I → J → ℝ) (c : ℝ)
    (wins : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ j, c * (∑ i, w i) ≤ ∑ i, w i * P i j) :
    ∃ p ∈ simplex J, ∀ i, c ≤ ∑ j, p j * P i j := by
  let v := fun (p : J → ℝ) i => (∑ j, p j * P i j) - c
  have ne : (simplex J).Nonempty := by
    let z := Classical.arbitrary J
    exact ⟨fun j => if j = z then 1 else 0,fun i => by by_cases h : i = z <;> simp [h],by simp⟩
  suffices ∃ p ∈ simplex J, ∀ i, 0 ≤ v p i by
    obtain ⟨p,hp,ok⟩ := this
    exact ⟨p,hp,fun i => sub_nonneg.mp (ok i)⟩
  apply least_loss v (fun i => by unfold v; fun_prop) simplex_compact ne
  intro p hp w hw
  obtain ⟨j,hj⟩ := wins w hw
  refine ⟨fun i => P i j - c,?_,?_⟩
  · simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_nonneg.mpr (by rw [mul_comm _ c]; exact hj)
  intro a b ha hb hab
  refine ⟨fun l => a*p l + if l = j then b else 0,⟨?_,?_⟩,?_⟩
  · intro l
    exact add_nonneg (mul_nonneg ha (hp.1 l)) (by split; exact hb; exact le_rfl)
  · simpa [Finset.sum_add_distrib,← Finset.mul_sum,hp.2] using hab
  · intro i
    unfold v
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
      ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    linarith [congrArg (· * c) hab]

variable {X : Type} [Fintype X]
abbrev Cases (H : Set (X → Bool)) := {S : Sample X // Realizable H S}

def prize (z : ℝ) (S T : Sample X) (f : X → Bool) : ℝ :=
  if T ⊆ S ∧ Fits f S then z^T.card else 0

omit [Fintype X] in
lemma prize_nonneg {z : ℝ} (hz : 0 ≤ z) (S T : Sample X) (f : X → Bool) :
    0 ≤ prize z S T f := by unfold prize; split <;> positivity

def Wins (H : Set (X → Bool)) (z c : ℝ) :=
  ∀ w : Cases H → ℝ, (∀ i, 0 ≤ w i) → ∃ d : Table X,
    c * (∑ i, w i) ≤ ∑ i, w i * ∑ T, prize z i.val T (d T)

def point (f : X → Bool) : Law X where
  prob g := if g = f then 1 else 0
  nonneg g := by split <;> norm_num
  total := by simp

def marginal (p : Table X → ℝ) (hp : p ∈ simplex (Table X)) (T : Sample X) : Law X :=
  blend Finset.univ p hp.1 hp.2.le (fun d => point (d T)) (point (fun _ => false))

lemma marginal_hit (p : Table X → ℝ) (hp : p ∈ simplex (Table X)) (S T : Sample X) :
    ∑ d, p d * (if Fits (d T) S then 1 else 0) ≤ (marginal p hp T).hit S := by
  have eq (f : X → Bool) : (point f).hit S = if Fits f S then 1 else 0 := by
    unfold Law.hit
    rw [Finset.sum_eq_single f]
    · simp [point]
    · intro g _ h
      simp [point,h]
    · simp
  unfold marginal
  simpa only [eq] using blend_hit Finset.univ p hp.1 hp.2.le
    (fun d => point (d T)) (point (fun _ => false)) S

#print axioms finite_game

end
end SampleCompression.SeedResearch.Rate
