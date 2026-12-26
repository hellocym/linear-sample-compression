import SampleCompressionRateLaw

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Make the decoder independent of the unknown sample size.
Reserve a summable share for each possible size. -/
variable {X : Type} [Fintype X] {k r : ℕ}

def share (i : ℕ) := ((i:ℝ)+1)⁻¹-((i:ℝ)+2)⁻¹

lemma share_lo (i : ℕ) : (((i:ℝ)+2)^2)⁻¹ ≤ share i := by
  unfold share
  field_simp
  linarith

lemma share_pos (i : ℕ) : 0 ≤ share i := (show 0 ≤ (((i:ℝ)+2)^2)⁻¹ by positivity).trans
  (share_lo i)

lemma share_le (n : ℕ) : ∑ i ∈ Finset.range n, share i ≤ 1 := by
  have eq : ∑ i ∈ Finset.range n, share i = 1-((n:ℝ)+1)⁻¹ := by
    have e := Finset.sum_range_sub' (fun i : ℕ => ((i:ℝ)+1)⁻¹) n
    simpa only [share,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,inv_one,
      add_assoc,one_add_one_eq_two] using e
  rw [eq]
  exact sub_le_self _ (by positivity)

def mix (q : ℕ → Sample X → Law X) (U : Sample X) : Law X :=
  blend (Finset.range (Fintype.card (X × Bool)+1)) share share_pos (share_le _)
    (fun i => pad (q i) U) (q 0 U)

lemma mix_hit (q : ℕ → Sample X → Law X) (U S : Sample X) (hU : U.card = k) :
    (((S.card:ℝ)+2)^2)⁻¹ * (((2:ℝ)^k)⁻¹ *
      (∑ T ∈ U.powerset, (q S.card T).hit S)) ≤ (mix q U).hit S := by
  have mem : S.card ∈ Finset.range (Fintype.card (X × Bool)+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
  subst k
  apply le_trans (mul_le_mul (share_lo S.card) (pad_hit (q S.card) U S)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun T _ => Law.hit_pos _ _))
    (share_pos S.card))
  unfold mix
  refine le_trans ?_ (blend_hit _ _ _ _ _ _ _)
  exact Finset.single_le_sum (f := fun i => share i*(pad (q i) U).hit S)
    (fun i _ => mul_nonneg (share_pos i) (Law.hit_pos _ _)) mem

def score (q : Sample X → Law X) (S : Sample X) (k : ℕ) :=
  ∑ U ∈ S.powersetCard k, (q U).hit S

theorem many_hits (q : ℕ → Sample X → Law X) {u : ℕ} {S : Sample X}
    (hu : 16 ≤ u) (hm : u*k ≤ S.card) (hs : S.card ≤ 2*u*k)
    (hk : 4*r+1 ≤ k)
    (hh : discount u^r ≤ ∑ T ∈ S.powerset, discount u^T.card * (q S.card T).hit S) :
    (((S.card:ℝ)+2)^2)⁻¹ * (((2:ℝ)^k)⁻¹ * ((u:ℝ)^k*(discount u^r/2))) ≤
      score (mix q) S k := by
  have he := extend hu hm hs hk (fun T => (q S.card T).hit S)
    (fun _ => Law.hit_pos _ _) (fun _ => Law.hit_le _ _) hh
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹))
    (by positivity : 0 ≤ (((S.card:ℝ)+2)^2)⁻¹))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun U hU => mix_hit q U S (Finset.mem_powersetCard.mp hU).2

#print axioms many_hits

end
end SampleCompression.SeedResearch.Rate
