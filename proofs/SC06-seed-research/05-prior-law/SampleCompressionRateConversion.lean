import SampleCompressionRateUniform

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! A different decoder table may be designed for each desired accuracy.
For the conversion it is enough to test the uniform weights at a
finite collection of scales. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {k l r b : ℕ}

def Tunable (H : Set (X → Bool)) (k l : ℕ) :=
  ∀ D : ℕ, 2 ≤ D → ∃ q : Sample X → Law X,
    ∀ S, Realizable H S → ∀ μ, Weights S μ →
      ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧
        1 ≤ (D:ℝ)^l * (q T).accurate S μ (1-(D:ℝ)⁻¹)

lemma Weighted.tunable (h : Weighted H k l) : Tunable H k l := by
  obtain ⟨q,ok⟩ := h
  exact fun D hd => ⟨q,fun S hs μ w => ok S hs μ w D hd⟩

lemma pool_prob (q : ℕ → Sample X → Law X) (T : Sample X) (f : X → Bool)
    {i : ℕ} (hi : i ≤ Fintype.card (X × Bool)) :
    (((i:ℝ)+2)^2)⁻¹ * (q i T).prob f ≤ (pool q T).prob f := by
  have mem := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  apply le_trans (mul_le_mul_of_nonneg_right (share_lo i) ((q i T).nonneg f))
  unfold pool blend
  apply le_trans _ (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (share_le _)) ((q 0 T).nonneg f)))
  exact Finset.single_le_sum (f := fun j => share j*(q j T).prob f)
    (fun j _ => mul_nonneg (share_pos j) ((q j T).nonneg f)) mem

lemma pool_near (q : ℕ → Sample X → Law X) (T S : Sample X) {i : ℕ}
    (hi : i ≤ S.card) (r : ℕ) :
    (q i T).near S r ≤ ((i:ℝ)+2)^2*(pool q T).near S r := by
  rw [← inv_mul_le_iff₀ (by positivity : 0 < ((i:ℝ)+2)^2)]
  unfold Law.near
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  split
  · exact pool_prob q T f (hi.trans (Finset.card_le_univ S))
  · simp

theorem Tunable.relaxed (h : Tunable H k l) (hk : k ≤ r) (hl : l+2 ≤ r) :
    Relaxed H r r := by
  have pick (i : ℕ) := h (i+2) (Nat.le_add_left _ _)
  choose q hq using pick
  refine ⟨pool q,fun S hs => ?_⟩
  by_cases ne : 0 < S.card
  · let i := S.card/r
    obtain ⟨T,sub,sz,hit⟩ := hq i S hs _ (equip_weights ne)
    push_cast at hit
    have hi : i ≤ S.card := Nat.div_le_self _ _
    have pos : (1:ℝ) ≤ (i:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    refine ⟨T,sub,sz.trans hk,hit.trans ?_⟩
    calc
      _ ≤ ((i:ℝ)+2)^l * (((i:ℝ)+2)^2*(pool q T).near S r) :=
        mul_le_mul_of_nonneg_left ((equip_accurate ne (by omega : 0 < r) _).trans
          (pool_near q T S hi r)) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ pos hl) (Law.near_nonneg _ _ _)
  have emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst S
  refine ⟨∅,Finset.Subset.refl _,by simp,?_⟩
  have total : (pool q ∅).near ∅ r = 1 := by simp [Law.near,errors,Law.total]
  simp only [total,mul_one]
  exact one_le_pow₀ (by simp)

theorem Tunable.size (h : Tunable H k l) (hk : k ≤ r) (hl : l+2 ≤ r)
    (hn : Fintype.card X ≤ 2^(2^b : ℕ)) : Compressible H (16*(36*r+b+10)) := by
  rw [show 36*r = 24*r+12*r by omega]
  exact (h.relaxed hk hl).size hn

#print axioms Weighted.tunable
#print axioms pool_near
#print axioms Tunable.relaxed
#print axioms Tunable.size

end
end SampleCompression.SeedResearch.Rate
