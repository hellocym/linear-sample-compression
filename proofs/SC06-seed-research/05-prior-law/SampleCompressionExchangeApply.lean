import SampleCompressionExchangeReduction

/-! Transfer the local trace criterion to arbitrary input domains. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

open Compactness
variable {Y : Finset X} {m r L : ℕ}

lemma zone_map {A B : Sample ↥Y} {y : ↥Y}
    (hx : y ∈ zone (Restrict H Y) d (dom A) B) :
    up Y y ∈ zone H d (dom (A.map (sampleEmbed Y))) (B.map (sampleEmbed Y)) := by
  obtain ⟨na,nb,lo,hi⟩ := hx
  rw [split_map H na,tr_map] at lo
  rw [version_map,tr_map,split_map _ na] at hi
  unfold zone
  simp only [dom_map,Set.mem_ofPred_eq,Finset.mem_map',Finset.card_map]
  exact ⟨na,nb,lo,hi⟩

lemma map_samples {U : Type} (A B : Sample U) (e : (U × Bool) ↪ (X × Bool)) :
    (A ∪ B).map e = A.map e ∪ B.map e := by rw [Finset.map_union]

theorem ZoneBound.restrict (h : ZoneBound H d t m) (Y : Finset X) :
    ZoneBound (Restrict H Y) d t m := by
  intro A B ha hb ds hr Z sub
  rw [version_map,tr_map,map_samples]
  apply h
  · rwa [Finset.card_map]
  · rwa [Finset.card_map]
  · rw [dom_map,dom_map]
    apply Finset.disjoint_left.mpr
    intro x hx he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.disjoint_left.mp ds hy (by simpa only [Finset.mem_map'] using he)
  · rw [← map_samples]
    exact realizable_map hr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  exact zone_map (sub hy)

theorem zone_bound (hd : VCAtMost H d) (ht : 0 < t)
    (hb : ZoneBound H d t (2^(r*L))) : Compressible H (4*t + 32*d*r + 6*L) := by
  by_cases hp : 0 < d
  · apply compressible_of_finite_restrictions
    intro Y
    exact zone_finite (vcAtMost_restrict hd Y) hp ht (hb.restrict Y)
  have hd0 : d = 0 := by omega
  subst d
  exact SideInformation.compressible_mono (compress_zero hd) (Nat.zero_le _)

theorem zone_linear (hd : VCAtMost H d)
    (hb : ZoneBound H d (5*d) (2^d)) : Compressible H (58*d) := by
  by_cases hp : 0 < d
  · have b : ZoneBound H d (5*d) (2^(1*d)) := by simpa using hb
    rw [show 58*d = 4*(5*d) + 32*d*1 + 6*d by ring]
    exact zone_bound hd (by omega) b
  have hd0 : d = 0 := by omega
  subst d
  exact compress_zero hd

#print axioms ZoneBound.restrict
#print axioms zone_bound
#print axioms zone_linear

end SampleCompression.SeedResearch.Exchange
