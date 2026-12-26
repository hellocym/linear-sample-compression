import SampleCompressionRateObstruction

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! If the discounted game fails, one distribution of partial samples
forces exponentially small success for every block count and decoder. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {r b : ℕ} {z c : ℝ}

def Hard (H : Set (X → Bool)) (r : ℕ) :=
  ∃ w ∈ simplex (Cases H), ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
    ∀ (n : ℕ) (d : Table (Fin n × X)), success w (r*n) d ≤ α^n

lemma witness (bad : ¬ Wins H z c) (hz : 0 ≤ z) :
    ∃ p ∈ simplex (Cases H), ∀ f : Table X, bill z p f < c := by
  unfold Wins at bad
  push Not at bad
  obtain ⟨w,hw,low⟩ := bad
  let M := ∑ i, w i
  have hm : 0 < M := by
    let f : Table X := fun _ _ => false
    have high : 0 < c*M := (bill_nonneg hz hw f).trans_lt (low f)
    have np : 0 ≤ M := Finset.sum_nonneg fun i _ => hw i
    exact np.lt_of_ne (fun eq => by rw [← eq,mul_zero] at high; exact lt_irrefl _ high)
  let p := fun i => w i/M
  refine ⟨p,⟨fun i => div_nonneg (hw i) hm.le,?_⟩,?_⟩
  · unfold p
    simp_rw [div_eq_mul_inv,← Finset.sum_mul,← div_eq_mul_inv]
    exact div_self hm.ne'
  intro f
  have eq : bill z p f = bill z w f / M := by
    unfold bill p
    simp_rw [div_mul_eq_mul_div,div_eq_mul_inv,Finset.sum_mul]
  rw [eq,div_lt_iff₀ hm]
  exact low f

theorem hard_of_loss (hz : 0 < z) (hz1 : z ≤ 1) (bad : ¬ Wins H z (z^r)) :
    Hard H r := by
  obtain ⟨w,hw,low⟩ := witness bad hz.le
  obtain ⟨f,_,best⟩ := Finset.exists_max_image Finset.univ (bill z w) Finset.univ_nonempty
  refine ⟨w,hw,bill z w f/z^r,div_nonneg (bill_nonneg hz.le hw.1 f) (by positivity),
    (div_lt_one (by positivity)).mpr (low f),?_⟩
  intro n d
  obtain ⟨g,ok⟩ := success_bound hz.le hz1 hw.1 d (r*n)
  rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
  exact ok.trans (pow_le_pow_left₀ (bill_nonneg hz.le hw.1 g)
    (best g (Finset.mem_univ _)) n)

theorem cover_or_hard (H : Set (X → Bool)) (r : ℕ) : Covered H r ∨ Hard H r := by
  by_cases h : ∀ u : ℕ, 16 ≤ u → Wins H (discount u) (discount u^r)
  · exact Or.inl (covered_of_wins h)
  push Not at h
  obtain ⟨u,hu,bad⟩ := h
  have lo : (16:ℝ) ≤ u := by exact_mod_cast hu
  have hp : (0:ℝ) < u := by linarith
  exact Or.inr (hard_of_loss (by unfold discount; positivity)
    ((disc_small lo).trans ((inv_le_one₀ hp).mpr (by linarith))) bad)

theorem strong_converse (hx : Fintype.card X ≤ 2^(2^b : ℕ))
    (bad : ¬ Compressible H (16*(6*r+b+10))) : Hard H r :=
  (cover_or_hard H r).resolve_left (fun h => bad (size_bound h hx))

#print axioms hard_of_loss
#print axioms cover_or_hard
#print axioms strong_converse

end
end SampleCompression.SeedResearch.Rate
