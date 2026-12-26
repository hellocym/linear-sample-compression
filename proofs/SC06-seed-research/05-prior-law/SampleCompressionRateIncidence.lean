import SampleCompressionRateFlag

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

variable {I V : Type} [Fintype I] [Fintype V] {r : I → V → ℕ}
  {c : V → I} {d : I → V}

def flip (y : V) (s : Finset V) := if y ∈ s then s.erase y else insert y s

omit [Fintype V] in
lemma flip_twice (y : V) (s : Finset V) : flip y (flip y s) = s := by
  by_cases h : y ∈ s
  · simp [flip,h]
  · simp [flip,h]

lemma incidence (bad : ¬ Rainbow r c) (a : I) :
    (∑ s : Finset V, if panel r c a s then (nextPoints r s).card else 0) =
    ∑ s : Finset V, if top r c a s then (twice s c).card else 0 := by
  let L := fun (s : Finset V) y => if panel r c a s ∧ y ∈ nextPoints r s then 1 else 0
  let R := fun (s : Finset V) y => if top r c a s ∧ y ∈ twice s c then 1 else 0
  have l (s : Finset V) :
      (if panel r c a s then (nextPoints r s).card else 0) = ∑ y, L s y := by
    by_cases p : panel r c a s <;> simp [L,p]
  have u (s : Finset V) :
      (if top r c a s then (twice s c).card else 0) = ∑ y, R s y := by
    by_cases p : top r c a s <;> simp [R,p]
  simp_rw [l,u]
  rw [Finset.sum_comm,Finset.sum_comm (f := R)]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_bij' (fun s _ => flip y s) (fun s _ => flip y s)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => flip_twice y _) (fun _ _ => flip_twice y _) ?_
  intro s _
  by_cases hy : y ∈ s
  · simp [L,R,flip,hy,nextPoints,twice]
  · have iff := no_rainbow bad a s y
    simp only [hy,not_false_eq_true,true_and,and_true] at iff
    simp only [L,R,flip,hy,ite_false,nextPoints,Finset.mem_filter,Finset.mem_univ,
      not_false_eq_true,true_and,iff]

#print axioms incidence

end Corner

end
end SampleCompression.SeedResearch.Rate
