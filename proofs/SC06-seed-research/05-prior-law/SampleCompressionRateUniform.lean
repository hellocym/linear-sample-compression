import SampleCompressionRateWeighted

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {k l r b n a : ℕ}

theorem Weighted.relaxed (h : Weighted H k l) (hk : k ≤ r) (hl : l ≤ r) (hr : 0 < r) :
    Relaxed H r r := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q,fun S hs => ?_⟩
  by_cases ne : 0 < S.card
  · let D := S.card/r+2
    obtain ⟨T,sub,sz,hit⟩ := hq S hs _ (equip_weights ne) D (Nat.le_add_left _ _)
    unfold D at hit
    push_cast at hit
    have pos : (1:ℝ) ≤ ((S.card/r:ℕ):ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) (S.card/r)]
    refine ⟨T,sub,sz.trans hk,hit.trans
      (mul_le_mul (pow_le_pow_right₀ pos hl) (equip_accurate ne hr _) ?_ (by positivity))⟩
    apply Finset.sum_nonneg
    intro f _
    split
    · exact (q T).nonneg f
    · exact le_rfl
  have emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst S
  refine ⟨∅,Finset.Subset.refl _,by simp,?_⟩
  have total : (q ∅).near ∅ r = 1 := by simp [Law.near,errors,Law.total]
  simp only [total,mul_one]
  exact one_le_pow₀ (by simp)

theorem Weighted.covered (h : Weighted H k l) (hk : k ≤ r) (hl : l ≤ r) (hr : 0 < r) :
    Covered H (6*r) := by
  rw [show 6*r = 2*(r+r+r) by omega]
  exact (h.relaxed hk hl hr).covered

theorem Weighted.size (h : Weighted H k l) (hk : k ≤ r) (hl : l ≤ r) (hr : 0 < r)
    (hn : Fintype.card X ≤ 2^(2^b : ℕ)) : Compressible H (16*(36*r+b+10)) := by
  rw [show 36*r = 6*(6*r) by omega]
  exact size_bound (h.covered hk hl hr) hn

theorem Weighted.exact (h : Weighted H k l) (hk : k ≤ r) (hl : l ≤ r) (hr : 0 < r) :
    KeyLaw H (192*r) := by
  rw [show 192*r = 32*(6*r) by omega]
  exact (h.covered hk hl hr).key_law (by omega)

theorem Covered.weighted (h : Covered H r) (hr : 0 < r) :
    Weighted H (32*r) (256*r) := by
  rw [show 256*r = 8*(32*r) by omega]
  exact (h.key_law hr).weighted (by omega)

theorem joint_weighted (hn : 0 < n) (hc : Compressible (Copies H n) a)
    (small : a ≤ r*n) (hr : 0 < r) : Weighted H (32*r) (256*r) :=
  (power_cover hn hc small).weighted hr

theorem weighted_or_hard (H : Set (X → Bool)) (hr : 0 < r) :
    Weighted H (32*r) (256*r) ∨ Hard H r :=
  (cover_or_hard H r).imp_left fun h => h.weighted hr

#print axioms Weighted.relaxed
#print axioms Weighted.covered
#print axioms Weighted.size
#print axioms Weighted.exact
#print axioms Covered.weighted
#print axioms joint_weighted
#print axioms weighted_or_hard

end
end SampleCompression.SeedResearch.Rate
