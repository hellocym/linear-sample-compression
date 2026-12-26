import SampleCompressionRateFull

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

/-! A single pair of functions handles every sample size. The second
conclusion uses the same reconstruction rule with arbitrary weights. -/
variable {X : Type} {H : Set (X → Bool)} {d : ℕ}

theorem flexible (hd : VCAtMost H d) (hp : 0 < d) :
    ∃ (E : Sample X → Sample X) (R : Sample X → X → Bool),
      ∀ S, Realizable H S →
        E S ⊆ S ∧ Fits (R (E S)) S ∧
        (∀ t : ℕ, 0 < t → S.card ≤ d*2^t → (E S).card ≤ 16*(384*d*t+d)+2) ∧
        (∀ t : ℕ, 0 < t → ∀ μ, Weights S μ →
          ∃ T : Sample X, T ⊆ S ∧ T.card ≤ 16*(384*d*t+d)+2 ∧
            1-((2:ℝ)^t)⁻¹ ≤ agreeMass S μ (R T)) := by
  obtain ⟨R,h⟩ := series hd hp
  have pick (S : Sample X) (hs : Realizable H S) :
      ∃ U : Sample X, U ⊆ S ∧ Fits (R U) S ∧
        ∀ t : ℕ, 0 < t → S.card ≤ d*2^t → U.card ≤ cost d t := by
    let B := S.powerset.filter fun U => Fits (R U) S
    have ne : B.Nonempty := by
      have lim : S.card ≤ d*2^(S.card+1) :=
        (Nat.le_succ S.card).trans (Nat.lt_two_pow_self.le.trans (le_mul_of_one_le_left
          (Nat.zero_le _) hp))
      obtain ⟨U,sub,_,fit⟩ := h.exact (Nat.succ_pos _) hs lim
      exact ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,fit⟩⟩
    obtain ⟨U,hu,minimal⟩ := Finset.exists_min_image B Finset.card ne
    obtain ⟨sub,fit⟩ := Finset.mem_filter.mp hu
    refine ⟨U,Finset.mem_powerset.mp sub,fit,fun t ht size => ?_⟩
    obtain ⟨V,vs,sz,vf⟩ := h.exact ht hs size
    exact (minimal V (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr vs,vf⟩)).trans sz
  refine ⟨fun S => if hr : Realizable H S then (pick S hr).choose else ∅,R,?_⟩
  intro S hs
  have ok := (pick S hs).choose_spec
  simp only [dite_eq_left hs]
  exact ⟨ok.1,ok.2.1,ok.2.2,fun _ ht _ w => h.accuracy ht hs w⟩

#print axioms flexible

end Resampling

end
end SampleCompression.SeedResearch.Rate
