import SampleCompressionRateTally

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {Z A : Type} {L m : ℕ}
abbrev Slots (L m : ℕ) := Fin L × Fin m

def voters (g : (Fin m → Z) → Bool) (u : Slots L m → Z)
    (σ : Equiv.Perm (Slots L m)) (i : Fin L) :=
  g (fun j => u (σ (i,j)))

def combined (g : (Fin m → Z) → Bool) (u : Slots L m → Z) := verdict (voters g u)

lemma permute_vote (g : (Fin m → Z) → Bool) {u v : Slots L m → Z}
    (e : Equiv.Perm (Slots L m)) (he : ∀ i, v (e i) = u i) :
    combined g u = combined g v := by
  have eq (b : Bool) :
      avg (fun σ => charge (voters g u σ) b) =
        avg (fun σ => charge (voters g v σ) b) := by
    have f (σ : Equiv.Perm (Slots L m)) : voters g u σ = voters g v (e*σ) := by
      funext i
      simp only [voters,Equiv.Perm.mul_apply,he]
    simp_rw [f]
    exact avg_equiv (Equiv.mulLeft e) (fun σ => charge (voters g v σ) b)
  unfold combined verdict
  rw [eq,eq]

variable [Fintype A] [Nonempty A]

omit [Nonempty A] in
lemma independent (g : (Fin m → Z) → Bool) (z : A → Z) (b : Bool)
    (σ : Equiv.Perm (Slots L m)) :
    avg (fun u : Slots L m → A => charge (voters g (z ∘ u) σ) b) =
      (avg fun u : Fin m → A => penalty (g (z ∘ u)) b)^L := by
  let e := (σ.symm.arrowCongr (Equiv.refl A)).trans (Equiv.curry (Fin L) (Fin m) A)
  let f := fun (_ : Fin L) (t : Fin m → A) => penalty (g (z ∘ t)) b
  have eq := mean_reindex e (fun u => ∏ i, f i (u i))
  rw [Exchange.mean_pi f] at eq
  simp only [f,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at eq
  exact eq

theorem error_bound (g : (Fin m → Z) → Bool) (z : A → Z) (b : Bool)
    (h : 3/4 ≤ avg (fun u : Fin m → A => bit (g (z ∘ u) = b))) (L : ℕ) :
    avg (fun u : Slots L m → A => bit (combined g (z ∘ u) ≠ b)) ≤ (7/8)^L := by
  apply le_trans (avg_le fun u : Slots L m → A => debt (voters g (z ∘ u)) b)
  rw [avg_swap (fun (u : Slots L m → A) σ => charge (voters g (z ∘ u) σ) b)]
  apply avg_bound
  intro σ
  rw [independent]
  exact pow_le_pow_left₀ (avg_nonneg (fun _ => by unfold penalty; split <;> norm_num))
    (penalty_le _ _ h) _

#print axioms permute_vote
#print axioms error_bound

end Resampling

end
end SampleCompression.SeedResearch.Rate
