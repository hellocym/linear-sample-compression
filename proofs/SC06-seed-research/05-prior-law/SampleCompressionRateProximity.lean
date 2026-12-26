import SampleCompressionRateLattice

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

variable {I : Type} [Fintype I] [Nonempty I] {N : ℕ}
abbrev Vertex (I : Type) [Fintype I] (N : ℕ) := I ⊕ Grid I N

def height (i : I) : Vertex I N → ℕ
  | .inl j => if i = j then 0 else N+2
  | .inr p => mass p i + 1

def paints (c : Grid I N → I) : Vertex I N → I
  | .inl i => i
  | .inr p => c p

def axes (i : I) := orderCode (height (N := N) i)

lemma scaffold (c : Grid I N → I) : Frame axes (paints c) Sum.inl := by
  refine ⟨fun _ => order_inj _,fun _ => rfl,?_,?_,?_⟩
  · intro i v ne
    apply order_strict
    cases v with
    | inl j =>
      have e : i ≠ j := fun e => ne (congrArg Sum.inl e.symm)
      simp [height,e]
    | inr p => simp [height]
  · intro i j ne v hv
    apply order_strict
    cases v with
    | inl k => exact False.elim (hv ⟨k,rfl⟩)
    | inr p =>
      simp only [height,ite_eq_right ne]
      exact Nat.succ_lt_succ (Nat.lt_succ_of_le (mass_le p i))
  · refine ⟨Sum.inr (Classical.arbitrary (Grid I N)),?_⟩
    rintro ⟨i,h⟩
    contradiction

/-- An almost full common submultiset of the differently colored
vertices. Only colors of positive residual weight are needed. -/
theorem common (c : Grid I N → I) :
    ∃ b : I → ℕ, N < (∑ i, b i) + Fintype.card I ∧
      ∀ i, 0 < b i → ∃ p : Grid I N, c p = i ∧ ∀ j, b j ≤ mass p j := by
  obtain ⟨s,hf,hcard,col⟩ := (scaffold c).rainbow
  have ne : s.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Fintype.card_pos)
  obtain ⟨f,h⟩ := minima_exists (axes (N := N)) ne
  have lo (i : I) (v) (hv : v ∈ s) : height i (f i) ≤ height i v :=
    le_of_not_gt fun bad => (order_strict bad).not_ge ((h i).2 v hv)
  let b := fun i => height i (f i) - 1
  refine ⟨b,?_,?_⟩
  · by_contra! bad
    have t : ∑ i, (b i + 1) ≤ N := by simpa [Finset.sum_add_distrib] using bad
    obtain ⟨p,hp⟩ := fill _ t
    obtain ⟨i,hi⟩ := hf (Sum.inr p)
    have le : height i (Sum.inr p) ≤ height i (f i) :=
      le_of_not_gt fun lt => (order_strict lt).not_ge (hi _ (h i).1)
    have k := hp i
    unfold b at k
    rw [height] at le
    omega
  · intro i hi
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (show i ∈ s.image (paints c) by
      rw [col]; exact Finset.mem_univ _)
    cases v with
    | inl j =>
      change j = i at eq
      subst j
      have z := lo i _ hv
      have zero : height (N := N) i (Sum.inl i) = 0 := by simp [height]
      rw [zero] at z
      unfold b at hi
      omega
    | inr p =>
      refine ⟨p,eq,fun j => ?_⟩
      have z := lo j _ hv
      rw [height] at z
      unfold b
      omega

#print axioms common

end Corner

end
end SampleCompression.SeedResearch.Rate
