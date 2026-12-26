import SampleCompressionRateIncidence

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

/-! The number of panels incident to full cells is odd on one side.
In the absence of a cell with all colors it is even on the other. -/
variable {I V : Type} [Fintype I] [Fintype V] {r : I → V → ℕ}
  {c : V → I} {d : I → V}

theorem Frame.rainbow [Nonempty I] (h : Frame r c d) : Rainbow r c := by
  by_contra bad
  let a := Classical.arbitrary I
  have eq := incidence bad a
  have l (s : Finset V) :
      (if panel r c a s then (nextPoints r s).card else 0) =
      (if s = rim d a then 1 else 0) +
        2*(if panel r c a s ∧ s ≠ rim d a then 1 else 0) := by
    by_cases hr : s = rim d a
    · subst s
      have p : panel r c a (rim d a) := ⟨(h.boundary a).1,h.rim_card a,h.rim_color a⟩
      simp [p,(h.boundary a).2]
    by_cases hp : panel r c a s
    · simp [hr,hp,h.panel_count hp hr]
    simp [hr,hp]
  have u (s : Finset V) :
      (if top r c a s then (twice s c).card else 0) =
      2*(if top r c a s then 1 else 0) := by
    by_cases ht : top r c a s
    · have t := two_repeats ht.2.2 (by rw [ht.2.1,
        Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ])
      simp [ht,t]
    simp [ht]
  simp_rw [l,u] at eq
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at eq
  have one : (∑ s : Finset V, if s = rim d a then 1 else 0) = 1 := by simp
  rw [one] at eq
  omega

#print axioms Frame.rainbow

end Corner

end
end SampleCompression.SeedResearch.Rate
