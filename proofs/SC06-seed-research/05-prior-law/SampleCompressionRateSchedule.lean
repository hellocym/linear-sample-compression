import SampleCompressionRateCommittee

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

/-! Combine countably many tagged rules. High-switch samples use the
odd length 8k+1, low-switch samples the even length 16k+2. All scales
share the same scan routine. This file uses the upstream switching and
Hall code lemmas from the Zhou--Rong--Lin formalization. -/
variable {X : Type}

abbrev Stages (X : Type) := ∀ k : ℕ, Sample X → TwoKeys.Msg (2*k) → X → Bool

def wide (k : ℕ) := 8*k+1

lemma reserve_room (k : ℕ) : 3*(3*k+2*k) ≤ 2*wide k := by unfold wide; omega

variable [LinearOrder X]

def readStage (D : Stages X) (k : ℕ) :=
  TwoKeys.unpack (TwoKeys.code (reserve_room k)).choose
    (fun t j => D k t.toFinset j)

def route (D : Stages X) (u : TwoKeys.Sample X) :=
  if u.length % 2 = 0 then TwoKeys.scan false u else readStage D (u.length/8) u

def master (D : Stages X) (u : TwoKeys.Sample X) :=
  TwoKeys.write u (route D u)

lemma route_hit (D : Stages X) (k : ℕ) (s t : TwoKeys.Sample X) (j : TwoKeys.Msg (2*k))
    (hs : TwoKeys.Sorted s) (ht : t.Sublist s) (hc : t.length ≤ k)
    (ok : TwoKeys.Fits (D k t.toFinset j) s) :
    ∃ v : TwoKeys.Sample X, v.Sublist s ∧ v.length ≤ 16*k+2 ∧ TwoKeys.Fits (master D v) s := by
  by_cases small : s.length ≤ 16*k+2
  · exact ⟨s,List.Sublist.refl _,small,TwoKeys.written _ _ (List.Sublist.refl _) _ _ ok
      (Or.inl rfl)⟩
  by_cases sw : 2*wide k ≤ TwoKeys.switches false s
  · let f := (TwoKeys.code (reserve_room k)).choose
    have spec := (TwoKeys.code (reserve_room k)).choose_spec
    obtain ⟨v,hv,len,out⟩ := TwoKeys.high (reserve_room k) f spec.1 spec.2
      (fun u j => D k u.toFinset j) s t j ht hc sw
    refine ⟨v,hv,by unfold wide at len; omega,TwoKeys.written _ _ hv _ _ ok (Or.inr ?_)⟩
    have val : v.length/8 = k := by unfold wide at len; omega
    have odd : v.length % 2 ≠ 0 := by unfold wide at len; omega
    rw [route,ite_eq_right odd,val]
    change readStage D k v = D k t.toFinset j at out
    rw [out]
    exact ok
  obtain ⟨v,hv,len,out⟩ := TwoKeys.few s false (16*k+2) hs
    (by unfold wide at sw; omega) (by omega)
  refine ⟨v,hv,len.le,TwoKeys.written _ _ hv _ _ ok (Or.inr ?_)⟩
  rw [route,ite_eq_left (by omega : v.length % 2 = 0)]
  exact out

#print axioms route_hit

end Resampling

end
end SampleCompression.SeedResearch.Rate
