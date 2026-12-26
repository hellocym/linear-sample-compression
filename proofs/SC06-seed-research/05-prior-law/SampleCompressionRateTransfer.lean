import SampleCompressionRateRadius

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! A certificate tested on bounded-length samples suffices on
arbitrarily long samples, provided the discount is enlarged. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)}
  {z w : ℝ} {D L N r : ℕ}

def ShortCover (H : Set (X → Bool)) (w : ℝ) (r M : ℕ) :=
  ∃ q : Sample X → Law X, ∀ S, Realizable H S → S.card ≤ M →
    w^r ≤ ∑ T ∈ S.powerset, w^T.card*(q T).hit S

lemma short_transfer (pd : 0 < D) (size : N = 2*D) (log : N ≤ 2^L)
    (hw : w = (N:ℝ)⁻¹) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (cond : 6 ≤ (D:ℝ)*z^2) (lo : w ≤ z/3)
    (h : ShortCover H w r (cutoff N L r)) :
    ∃ q : Sample X → Law X, ∀ S, Realizable H S →
      w^r/2 ≤ ∑ U ∈ S.powerset, z^U.card*(q U).hit S := by
  have pn : 0 < N := by omega
  have pos : 0 ≤ w := by rw [hw]; positivity
  obtain ⟨q,ok⟩ := h
  refine ⟨corrected q,fun S hs => ?_⟩
  by_cases ne : 0 < S.card
  · let a := 1-(D:ℝ)⁻¹
    have ha : 0 ≤ a := sub_nonneg.mpr ((inv_le_one₀ (by positivity : (0:ℝ) < D)).mpr
      (by exact_mod_cast pd))
    have eq : a+w = 1-(N:ℝ)⁻¹ := by
      rw [hw,size]
      unfold a
      push_cast
      field_simp
      ring
    obtain ⟨R,sub,len,low⟩ := (failing_support q S (equip S) a).subsample
      (equip_weights ne) ha pos (cutoff N L r)
    rw [eq,mul_one] at low
    have tiny : loadSum (failing q S (equip S) a) w R ≤ w^(r+1) :=
      (low.trans (decay_cut pn log r)).trans_eq (by rw [hw])
    have hr : Realizable H R := by
      obtain ⟨f,hf,fit⟩ := hs
      exact ⟨f,hf,fun x y hy => fit x y (sub hy)⟩
    have bound : w^r ≤ w^(r+1) + ∑ U ∈ S.powerset, z^U.card*(corrected q U).hit S := by
      apply le_trans (ok R hr len)
      apply le_trans _ (add_le_add tiny (all_messages q hs ne pd hz hz' cond pos lo sub))
      unfold loadSum a
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (training_split q S R T _ _) (by positivity)
    rw [pow_succ] at bound
    linarith [mul_le_mul_of_nonneg_left (show w ≤ 1/2 by linarith) (pow_nonneg pos r)]
  have empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst S
  have fit (f : X → Bool) : Fits f ∅ := fun _ _ hb => False.elim (by simp at hb)
  simp only [Finset.powerset_empty,Finset.sum_singleton,Finset.card_empty,pow_zero,one_mul,
    Law.hit,fit,ite_true,Law.total]
  linarith [pow_le_one₀ pos (by linarith : w ≤ 1) (n := r)]

#print axioms short_transfer

end
end SampleCompression.SeedResearch.Rate
