import SampleCompressionRateProximity

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

/-! Compare two histograms by injecting every training tuple drawn
from the smaller one into the larger collection. -/
variable {I : Type} [Fintype I] {m N : ℕ}

abbrev Positions (b : I → ℕ) := Σ i, Fin (b i)

def draws (b : I → ℕ) (F : (Fin m → I) → ℚ) :=
  avg fun u : Fin m → Positions b => F (fun j => (u j).1)

lemma count (b : I → ℕ) : Fintype.card (Positions b) = ∑ i, b i := by
  simp [Positions,Fintype.card_sigma]

lemma increase {b p : I → ℕ} (le : ∀ i, b i ≤ p i)
    (F : (Fin m → I) → ℚ) (hn : ∀ u, 0 ≤ F u) :
    ((∑ i, b i : ℕ):ℚ)^m*draws b F ≤ ((∑ i, p i : ℕ):ℚ)^m*draws p F := by
  let ι : Positions b → Positions p := fun x => ⟨x.1,Fin.castLE (le x.1) x.2⟩
  have inj : Function.Injective ι := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    simp only [ι,Sigma.mk.injEq] at e
    obtain ⟨rfl,eq⟩ := e
    have he := congrArg Fin.val (eq_of_heq eq)
    rw [show x = y from Fin.ext he]
  let emb := fun u : Fin m → Positions b => fun j => ι (u j)
  have full : Function.Injective emb :=
    fun _ _ eq => funext fun j => inj (congrFun eq j)
  have sum (c : I → ℕ) :
      ((∑ i, c i : ℕ):ℚ)^m*draws c F =
      ∑ u : Fin m → Positions c, F (fun j => (u j).1) := by
    unfold draws avg
    rw [show ((∑ i, c i : ℕ):ℚ)^m = (Fintype.card (Fin m → Positions c):ℚ) by
      rw [Fintype.card_fun,Fintype.card_fin,count,Nat.cast_pow]]
    by_cases h : Nonempty (Fin m → Positions c)
    · field_simp
    have := not_nonempty_iff.mp h
    simp
  rw [sum,sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image emb)) (fun _ _ _ => hn _))
  rw [Finset.sum_image full.injOn]

#print axioms increase

end Resampling

end
end SampleCompression.SeedResearch.Rate
