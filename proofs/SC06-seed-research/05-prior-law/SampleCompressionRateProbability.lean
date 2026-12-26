import SampleCompressionRateScale

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {r n a : ℕ}

theorem Covered.key_law (h : Covered H r) (hr : 0 < r) : KeyLaw H (32*r) := by
  have pick (i : ℕ) := h (16+4*i) (by omega)
  choose q hq using pick
  refine ⟨pool q,fun S hs => ?_⟩
  let i := S.card/(32*r)
  let u := 16+4*i
  have hu : (16:ℝ) ≤ u := by exact_mod_cast (show 16 ≤ u by unfold u; omega)
  have hm : (S.card:ℝ) ≤ 2*(u:ℝ)*((5*r:ℕ):ℝ) := by exact_mod_cast scale_size hr S.card
  obtain ⟨T,sub,card,lo⟩ := good_key (q i) hu hm (show 4*r+1 ≤ 5*r by omega) (hq i S hs)
  refine ⟨T,sub,by omega,?_⟩
  have hi : i ≤ S.card := Nat.div_le_self _ _
  exact scaled_hit hr (show (2:ℝ) ≤ (i:ℝ)+2 by simp) hu
    (by unfold u; push_cast; linarith) (Law.hit_pos _ _) lo (pool_le q T S hi)

theorem power_key_law (hn : 0 < n) (hc : Compressible (Copies H n) a)
    (small : a ≤ r*n) (hr : 0 < r) : KeyLaw H (32*r) :=
  (power_cover hn hc small).key_law hr

theorem not_key_hard (hr : 0 < r) (bad : ¬ KeyLaw H (32*r)) : Hard H r :=
  (cover_or_hard H r).resolve_left (fun h => bad (h.key_law hr))

#print axioms Covered.key_law
#print axioms power_key_law
#print axioms not_key_hard

end
end SampleCompression.SeedResearch.Rate
