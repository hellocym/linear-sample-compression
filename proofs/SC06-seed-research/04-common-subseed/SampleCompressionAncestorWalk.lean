import SampleCompressionAncestorColors

namespace SampleCompression.SeedResearch.Ancestor
open scoped Classical
noncomputable section

variable {s : ℕ} {I : Type} (P : I → Point s)
    (f : I → I) (step : ∀ i, nextColor (P i) ∈ (P (f i)).val)
include step

lemma advance (x : I) (n j : ℕ) (h : j+n ≤ s) :
    tag (nextColor (P x)) ∈ layer (nextColor (P (f^[n] x))) (j+n) := by
  induction n with
  | zero => exact own _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc]
    exact inherit_layer (step _) _ h (ih (by omega))

lemma no_return (x : I) (n : ℕ) (h : n < s) : f^[n+1] x ≠ x := by
  intro e
  rw [Function.iterate_succ_apply'] at e
  have hm := advance P f step x n (s-n) (by omega)
  rw [Nat.sub_add_cancel h.le] at hm
  have edge := step (f^[n] x)
  rw [e] at edge
  exact avoids edge hm

lemma no_repeat (x : I) (i j : Fin (s+1)) (h : i < j) :
    f^[i.val] x ≠ f^[j.val] x := by
  intro he
  let n := j.val - i.val - 1
  have lt : i.val < j.val := h
  have eq : j.val = n+1+i.val := by unfold n; omega
  rw [eq,Function.iterate_add_apply] at he
  exact no_return P f step _ n (by unfold n; omega) he.symm

omit step in
theorem sink [Fintype I] [Nonempty I] (size : Fintype.card I ≤ s) :
    ∃ i : I, ∀ j : I, nextColor (P i) ∉ (P j).val := by
  by_contra! bad
  choose g hg using bad
  let x := Classical.choice (inferInstance : Nonempty I)
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (s+1) => g^[n.val] x) (by rw [Fintype.card_fin]; omega)
  rcases lt_or_gt_of_ne ne with h|h
  · exact no_repeat P g hg x i j h e
  · exact no_repeat P g hg x j i h e.symm

#print axioms no_return
#print axioms sink

end
end SampleCompression.SeedResearch.Ancestor
