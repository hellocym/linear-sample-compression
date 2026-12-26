import SampleCompressionExchangePairs

/-! A uniform 1/4-net bound with explicit constants. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {Y : Type} {d m : ℕ} {H : Set (Y → Bool)}

lemma pair_avg {A : Type} [Fintype A] (g : A × A → ℚ) :
    avg g = avg (fun u => avg fun v => g (u,v)) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,
    ← Finset.sum_mul,mul_assoc,mul_inv_rev]

lemma bound_pairs [Fintype Y] [Nonempty Y] (hd : VCAtMost H d) (b : Y → Bool)
    (g : (Fin m → Y) → Y → Bool) (hg : ∀ u, g u ∈ H)
    (ht : ∀ u i, g u (u i) = b (u i)) :
    avg (fun u => (avg (fun y => if g u y = b y then (1:ℚ) else 2))^m) ≤
      (16:ℚ)^d*(17/16:ℚ)^(m*2) := by
  let R (z : Pair Y m) := ∏ i, reward
    (decide (g z.1 (z.1 i) = b (z.1 i))) (decide (g z.1 (z.2 i) = b (z.2 i)))
  have up : avg R ≤ (16:ℚ)^d*(17/16:ℚ)^(m*2) := by
    have s (a : Fin m → Bool) : avg (fun z => R (flip a z)) = avg R :=
      avg_equiv (inverse a).toPerm R
    have e := avg_swap (fun (a : Fin m → Bool) (z : Pair Y m) => R (flip a z))
    simp_rw [s,avg_const] at e
    rw [e]
    exact avg_bound (fun z => swapped hd b z (fun y => g y.1) (fun y => hg y.1))
  rw [pair_avg] at up
  apply le_trans _ up
  apply le_of_eq
  apply avg_congr
  intro u
  let f (y : Y) : ℚ := if g u y = b y then 1 else 2
  have eq (v : Fin m → Y) : R (u,v) = ∏ i, f (v i) := by
    simp [R,reward,ht,f]
  simp_rw [eq]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (mean_pi (fun _ : Fin m => f)).symm

theorem net [Fintype Y] [Nonempty Y] (hd : VCAtMost H d) (hp : 0 < d) (b : Y → Bool) :
    ∃ u : Fin (32*d) → Y, ∀ g ∈ H, (∀ i, g (u i) = b (u i)) →
      4*(Finset.univ.filter fun y => g y ≠ b y).card < Fintype.card Y := by
  by_contra! h
  choose g hg ht he using h
  have low (u) : (5/4:ℚ) ≤ avg (fun y => if g u y = b y then (1:ℚ) else 2) := by
    have e (y) : (if g u y = b y then (1:ℚ) else 2) =
        1 + if g u y ≠ b y then 1 else 0 := by
      by_cases h : g u y = b y <;> simp [h]; norm_num
    rw [avg,le_div_iff₀ (by positivity)]
    simp_rw [e]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_boole]
    have hi : (Fintype.card Y : ℚ) ≤ 4*((Finset.univ.filter fun y => g u y ≠ b y).card:ℚ) :=
      by exact_mod_cast he u
    linarith
  have lim : (5/4:ℚ)^(32*d) ≤ 16^d*(17/16:ℚ)^(32*d*2) := by
    apply le_trans _ (bound_pairs hd b g hg ht)
    exact (avg_const (A := Fin (32*d) → Y) _).symm.le.trans
      (avg_le (fun u => pow_le_pow_left₀ (by norm_num) (low u) _))
  rw [mul_right_comm 32 d 2,pow_mul,pow_mul (17/16:ℚ),← mul_pow] at lim
  exact (pow_lt_pow_left₀ (by norm_num : (16:ℚ)*(17/16)^(32*2) < (5/4)^32)
    (by positivity) hp.ne').not_ge lim

#print axioms net

end SampleCompression.SeedResearch.Exchange
