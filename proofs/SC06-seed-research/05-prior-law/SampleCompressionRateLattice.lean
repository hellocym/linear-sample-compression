import SampleCompressionRateColor

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

/-! Integer weights on a finite set. A spare coordinate absorbs any
unassigned mass. -/
variable {I : Type} [Fintype I] {N : ℕ}

abbrev Grid (I : Type) [Fintype I] (N : ℕ) :=
  {p : I → Fin (N+1) // ∑ i, (p i).val = N}

def mass (p : Grid I N) (i : I) := (p.val i).val

lemma mass_le (p : Grid I N) (i : I) : mass p i ≤ N :=
  Nat.le_of_lt_succ (p.val i).isLt

lemma mass_total (p : Grid I N) : ∑ i, mass p i = N := p.property

theorem fill [Nonempty I] (b : I → ℕ) (hb : ∑ i, b i ≤ N) :
    ∃ p : Grid I N, ∀ i, b i ≤ mass p i := by
  let j := Classical.arbitrary I
  let t := fun i => b i + if i = j then N - ∑ u, b u else 0
  have sum : ∑ i, t i = N := by
    simp [t,Finset.sum_add_distrib,Nat.add_sub_of_le hb]
  have le (i) : t i < N+1 := Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans sum.le)
  exact ⟨⟨fun i => ⟨t i,le i⟩,sum⟩,fun _ => Nat.le_add_right _ _⟩

instance grid_inhabited [Nonempty I] : Nonempty (Grid I N) :=
  let h := fill (N := N) (fun _ : I => 0) (by simp)
  ⟨h.choose⟩

variable {V : Type} [Fintype V]

def orderCode (w : V → ℕ) (x : V) :=
  w x * Fintype.card V + (Fintype.equivFin V x).val

lemma order_strict {w : V → ℕ} {x y : V} (lt : w x < w y) :
    orderCode w x < orderCode w y := by
  have h := Nat.mul_le_mul_right (Fintype.card V) lt
  change (w x+1)*Fintype.card V ≤ _ at h
  rw [Nat.add_mul,one_mul] at h
  unfold orderCode
  have h' := (Fintype.equivFin V x).isLt
  omega

lemma order_inj (w : V → ℕ) : Function.Injective (orderCode w) := by
  intro x y eq
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exact False.elim ((order_strict h).ne eq)
  · unfold orderCode at eq
    rw [h] at eq
    exact (Fintype.equivFin V).injective (Fin.ext (Nat.add_left_cancel eq))
  · exact False.elim ((order_strict h).ne eq.symm)

#print axioms fill
#print axioms order_inj

end Corner

end
end SampleCompression.SeedResearch.Rate
