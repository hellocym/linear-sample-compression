import SampleCompressionRateRisk

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

/-! One fixed proper consistent learner on arbitrary labeled tuples. -/
variable {X : Type} {H : Set (X → Bool)} {d m : ℕ} {S : Sample X}

def training (u : Fin m → X × Bool) := Finset.univ.image u

def learn (H : Set (X → Bool)) (u : Fin m → X × Bool) : X → Bool :=
  if h : Realizable H (training u) then h.choose else fun _ => false

lemma learns (hs : Realizable H S) (u : Fin m → ↥S) :
    learn H (fun i => (u i).val) ∈ H ∧
      ∀ i, learn H (fun i => (u i).val) (u i).val.1 = (u i).val.2 := by
  let v := fun i => (u i).val
  have h : Realizable H (training v) := by
    obtain ⟨f,mem,hf⟩ := hs
    have sub : training v ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (u i).property
    exact ⟨f,mem,fun x b hb => hf x b (sub hb)⟩
  have eq : learn H v = h.choose := dite_eq_left h
  exact ⟨eq.symm ▸ h.choose_spec.1,fun i => by
    change learn H v _ = _
    rw [eq]
    exact h.choose_spec.2 _ _ (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩

theorem reservoir (hd : VCAtMost H d) (hp : 0 < d)
    (hs : Realizable H S) (ne : S.Nonempty) :
    ∃ p : ↥S → ℕ, (∑ i, p i) = 32*(64*d)*S.card ∧
      ∀ x ∈ S, 3/4 ≤ draws (m := 64*d) p
        (fun u => bit (learn H (fun i => (u i).val) x.1 = x.2)) := by
  have : Nonempty ↥S := ne.to_subtype
  let z := fun y : ↥S => y.val.1
  let b := fun y : ↥S => y.val.2
  let g := fun u : Fin (64*d) → ↥S => learn H (fun i => (u i).val) ∘ z
  obtain ⟨p,sum,ok⟩ := all_tests (pullback_vcAtMost hd z) hp b g
    (fun u => ⟨_,(learns hs u).1,rfl⟩) (fun u => (learns hs u).2)
  rw [Fintype.card_coe] at sum
  exact ⟨p,sum,fun x hx => ok ⟨x,hx⟩⟩

#print axioms reservoir

end Resampling

end
end SampleCompression.SeedResearch.Rate
