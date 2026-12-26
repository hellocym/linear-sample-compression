import SampleCompressionRateNecessity

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! An ordinary obstruction on any domain gives a finite witness.
Unless such a witness has many distinct rows AND columns, one fixed
input law forces exponential decay for every number of copies. -/
variable {X : Type} {H : Set (X → Bool)} {b d r : ℕ}

def Many (J : Set (X → Bool)) [Fintype X] (b : ℕ) : Prop :=
  2^(2^b : ℕ) < Fintype.card (ColumnDomain J) ∧ 2^(2^b : ℕ) < Fintype.card J

def Alternative [Fintype X] (H : Set (X → Bool)) (r b : ℕ) :=
  Hard (ColumnClass H) r ∨ Many H b

theorem obstruction [Fintype X] (hd : VCAtMost H d)
    (bad : ¬ Compressible H (16*(6*r+(b+d+3)+10))) :
    Alternative H r b := by
  by_cases h : Hard (ColumnClass H) r
  · exact Or.inl h
  have hh : 2^(2^(b+d+3) : ℕ) < Fintype.card (ColumnDomain H) := by
    by_contra! small
    exact h (strong_converse small (fun hc => bad (columns hc)))
  refine Or.inr ⟨lt_of_le_of_lt ?_ hh,?_⟩
  · exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  · by_contra! small
    exact hh.not_ge (column_count hd small)

theorem local_witness (hd : VCAtMost H d)
    (bad : ¬ Compressible H (16*(6*r+(b+d+3)+10))) :
    ∃ A : Finset X, ¬ Compressible (Compactness.Restrict H A) (16*(6*r+(b+d+3)+10)) ∧
      Alternative (Compactness.Restrict H A) r b := by
  obtain ⟨A,hA⟩ := Compactness.not_compressible_finite_witness bad
  exact ⟨A,hA,obstruction (H := Compactness.Restrict H A) (r := r) (b := b)
    (Compactness.vcAtMost_restrict hd A) hA⟩

theorem subexponential [Fintype X] (hx : Fintype.card X ≤ 2^(2^b : ℕ))
    (easy : ∀ p ∈ simplex (Cases H), ∀ α : ℝ, 0 ≤ α → α < 1 →
      ∃ (n : ℕ) (d : Table (Fin n × X)), α^n < success p (r*n) d) :
    Compressible H (16*(6*r+b+10)) := by
  by_contra bad
  obtain ⟨p,hp,α,lo,hi,low⟩ := strong_converse hx bad
  obtain ⟨n,d,win⟩ := easy p hp α lo hi
  exact win.not_ge (low n d)

#print axioms obstruction
#print axioms local_witness
#print axioms subexponential

end
end SampleCompression.SeedResearch.Rate
