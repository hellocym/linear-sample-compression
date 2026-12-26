import SampleCompressionRatePowerLaw

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {k e b r : ℕ}

lemma scale_down {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/3) (t : ℕ) :
    z^(2*t) ≤ (z/3)^t := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _

theorem Relaxed.covered (h : Relaxed H k e) : Covered H (2*(k+e+k)) := by
  obtain ⟨q,hq⟩ := h.uniform
  intro u hu
  have lo : (16:ℝ) ≤ u := by exact_mod_cast hu
  have pos := disc_nonneg u
  have hi : discount u ≤ 1/3 := by
    apply (disc_small lo).trans
    rw [← one_div,div_le_div_iff₀ (by linarith : (0:ℝ) < u) (by norm_num)]
    linarith
  exact ⟨q,fun S hs => (scale_down pos hi _).trans (hq _ pos (by linarith) S hs)⟩

theorem KeyLaw.covered (h : KeyLaw H k) : Covered H (4*k) := by
  simpa only [show 2*(k+0+k) = 4*k by omega] using (relaxed_zero.mpr h).covered

theorem Relaxed.size (h : Relaxed H k e) (hn : Fintype.card X ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(24*k+12*e+b+10)) := by
  rw [show 24*k+12*e = 6*(2*(k+e+k)) by omega]
  exact size_bound h.covered hn

theorem Relaxed.exact (h : Relaxed H k e) (hk : 0 < k) :
    KeyLaw H (64*(k+e+k)) := by
  rw [show 64*(k+e+k) = 32*(2*(k+e+k)) by omega]
  exact h.covered.key_law (by omega)

theorem relaxed_or_hard (H : Set (X → Bool)) (hr : 0 < r) (e : ℕ) :
    Relaxed H (32*r) e ∨ Hard H r :=
  (cover_or_hard H r).imp_left fun h => (h.key_law hr).relax e

#print axioms Relaxed.covered
#print axioms KeyLaw.covered
#print axioms Relaxed.size
#print axioms Relaxed.exact
#print axioms relaxed_or_hard

end
end SampleCompression.SeedResearch.Rate
