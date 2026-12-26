import SampleCompressionExchangeFlow

/-! The stationary law simultaneously balances every signed product.
All fresh labels are chosen fairly, with the same input for both labels. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {k : ℕ} {F : Finset (Sample X)}

def Flow (F : Finset (Sample X)) (k : ℕ) (x : ↥F → X) (w : ↥F → ℚ) :=
  ∀ g : Sample X → ℚ, (2*(k:ℚ)) * (∑ t, w t * g t.val) =
    ∑ t, w t * ∑ p ∈ t.val, (g (swapIn t.val p (x t) false) + g (swapIn t.val p (x t) true))

lemma Core.flow (h : Core H k F) :
    ∃ (x : ↥F → X) (w : ↥F → ℚ), (∀ t, Move H F t.val (x t)) ∧
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧ Flow F k x w := by
  let _ : Nonempty ↥F := h.nonempty.to_subtype
  choose x hx using fun t : ↥F => h.move t.val t.property
  let atB (t u : ↥F) (p : X × Bool) (b : Bool) : ℚ :=
    if swapIn t.val p (x t) b = u.val then 1 else 0
  let P (t u : ↥F) := ∑ p ∈ t.val, (atB t u p false + atB t u p true)
  have pos (t u) : 0 ≤ P t u := by
    apply Finset.sum_nonneg
    intro p _
    unfold atB
    split <;> split <;> norm_num
  have step (t : ↥F) (g : Sample X → ℚ) : ∑ u, P t u * g u.val =
      ∑ p ∈ t.val, (g (swapIn t.val p (x t) false) + g (swapIn t.val p (x t) true)) := by
    unfold P
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    have one (b : Bool) : ∑ u : ↥F, atB t u p b * g u.val = g (swapIn t.val p (x t) b) := by
      let v : ↥F := ⟨_,((hx t).2 b).2 p hp⟩
      rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
      · simp [atB,v]
      intro u _ ne
      have nu : swapIn t.val p (x t) b ≠ u.val := fun e => ne (Subtype.ext e.symm)
      simp [atB,nu]
    simp only [add_mul,Finset.sum_add_distrib,one]
  have row (t) : ∑ u, P t u = 2*(k:ℚ) := by
    simpa [one_add_one_eq_two,(h.legal t.val t.property).2,mul_comm] using
      step t (fun _ => 1)
  obtain ⟨w,hw,hs,he⟩ := stationary P _ (by positivity) pos row
  refine ⟨x,w,hx,hw,hs,fun g => ?_⟩
  simp_rw [← step _ g]
  rw [Finset.mul_sum]
  simp only [← mul_assoc,← he,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

#print axioms Core.flow

end SampleCompression.SeedResearch.Exchange
