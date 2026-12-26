import SampleCompressionRateEquilibrium

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

open Corner
variable {I : Type} [Fintype I] [Nonempty I] {m N n M : ℕ}

lemma retained (hm : 0 < m) (hn : 0 < n) (eq : N = 32*m*n) (close : N < M+n) :
    (N:ℚ)^m*(3/4) ≤ (M:ℚ)^m*(4/5) := by
  have pn : (0:ℚ) < N := by rw [eq]; positivity
  have mf : (32:ℚ)*m*n = N := by exact_mod_cast eq.symm
  have mc : (N:ℚ) < M+n := by exact_mod_cast close
  have h : -2 ≤ (M:ℚ)/N - 1 := by linarith [show 0 ≤ (M:ℚ)/N by positivity]
  have l : (31:ℚ)/32 ≤ 1 + (m:ℚ)*((M:ℚ)/N - 1) := by
    field_simp
    nlinarith [mul_lt_mul_of_pos_left mc (show (0:ℚ) < m by positivity)]
  have r := l.trans (one_add_mul_le_pow h m)
  rw [show 1+((M:ℚ)/N-1)=(M:ℚ)/N by ring,div_pow,le_div_iff₀ (by positivity)] at r
  linarith [show 0 < (N:ℚ)^m by positivity]

/-- One integer histogram under which every coordinate has high
accuracy. Its denominator is linear in both the tuple length and
the size of the training universe. -/
theorem equilibrium (hm : 0 < m) (F : I → (Fin m → I) → ℚ) (pos : ∀ i u, 0 ≤ F i u)
    (good : ∀ b : I → ℕ, 0 < ∑ i, b i → ∃ i, 0 < b i ∧ 4/5 ≤ draws b (F i)) :
    ∃ p : I → ℕ, (∑ i, p i) = 32*m*Fintype.card I ∧ ∀ i, 3/4 ≤ draws p (F i) := by
  let N := 32*m*Fintype.card I
  have ht : 0 < Fintype.card I := Fintype.card_pos
  have pn : 0 < N := by unfold N; positivity
  by_contra bad
  have weak (p : Grid I N) : ∃ i, draws (mass p) (F i) < 3/4 := by
    by_contra! h
    exact bad ⟨mass p,mass_total p,h⟩
  choose c hc using weak
  obtain ⟨b,close,all⟩ := common c
  have high : Fintype.card I ≤ N := le_mul_of_one_le_left (by omega) (by omega)
  obtain ⟨i,hi,ok⟩ := good b (by omega)
  obtain ⟨p,tag,le⟩ := all i hi
  have hp := hc p
  rw [tag] at hp
  have small := increase le (F i) (pos i)
  rw [mass_total] at small
  have hn : (0:ℚ) < (N:ℚ)^m := by positivity
  exact (mul_lt_mul_of_pos_left hp hn).not_ge
    ((retained hm ht rfl close).trans
      ((mul_le_mul_of_nonneg_left ok (by positivity)).trans small))

#print axioms equilibrium

end Resampling

end
end SampleCompression.SeedResearch.Rate
