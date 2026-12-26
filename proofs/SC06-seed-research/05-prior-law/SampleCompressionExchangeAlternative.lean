import SampleCompressionExchangeSpokes

/-! A single region must support both kinds of witnesses.
They can occur on different finite subsets of that region. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

open Compactness
variable {s m r L : ℕ}

def JointBound (H : Set (X → Bool)) (d t s m : ℕ) :=
  ∀ A B : Sample X, A.card = t → B.card < 3*t → Disjoint (dom A) (dom B) →
    Realizable H (A ∪ B) →
    ∀ U : Finset X, (↑U : Set X) ⊆ zone H d (dom A) B → s < U.card →
    ∀ z ∈ zone H d (dom A) B, z ∉ U →
      HasStar (either (version H (A ∪ B)) U z) U →
    ∀ Z : Finset X, (↑Z : Set X) ⊆ zone H d (dom A) B →
      tr (version H (A ∪ B)) Z ≤ m

theorem joint_finite [Fintype X] (hd : VCAtMost H d) (hp : 0 < d) (ht : 0 < t)
    (hs : 32*d*r + 6*L ≤ s) (hb : JointBound H d t s (2^(r*L))) :
    Compressible H (4*t+s) := by
  apply compress
  intro F h
  obtain ⟨A,B,ac,bc,ds,hr,G,hg,hz⟩ := localize h hd ht (by omega)
  have le := Finset.card_union_le A B
  obtain ⟨U,hu,uc,z,mem,out,star⟩ := local_star hg hz
  have lt := local_size (r := r) (L := L) hg hz (version_vc hd _) hp (by omega)
  exact lt.not_ge (hb _ _ ac bc ds hr U hu (by omega) z mem out star _ (by simp))

theorem JointBound.restrict (h : JointBound H d t s m) (Y : Finset X) :
    JointBound (Restrict H Y) d t s m := by
  intro A B ha hb ds hr U hu hc z mem out star Z sub
  rw [version_map,tr_map,map_samples]
  rw [version_map,map_samples] at star
  refine h _ _ (by rwa [Finset.card_map]) (by rwa [Finset.card_map]) ?_ ?_
    _ ?_ (by rwa [Finset.card_map]) _ (zone_map mem)
    (by simpa only [Finset.mem_map'] using out) (star_lift star) _ ?_
  · rw [dom_map,dom_map]
    apply Finset.disjoint_left.mpr
    intro x hx he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.disjoint_left.mp ds hy (by simpa only [Finset.mem_map'] using he)
  · rw [← map_samples]
    exact realizable_map hr
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact zone_map (hu hy)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  exact zone_map (sub hy)

theorem joint_bound (hd : VCAtMost H d) (ht : 0 < t) (hs : 32*d*r + 6*L ≤ s)
    (hb : JointBound H d t s (2^(r*L))) : Compressible H (4*t+s) := by
  by_cases hp : 0 < d
  · apply compressible_of_finite_restrictions
    intro Y
    exact joint_finite (vcAtMost_restrict hd Y) hp ht hs (hb.restrict Y)
  have hd0 : d = 0 := by omega
  subst d
  exact SideInformation.compressible_mono (compress_zero hd) (Nat.zero_le _)

theorem joint_linear (hd : VCAtMost H d)
    (hb : JointBound H d (5*d) (38*d) (2^d)) : Compressible H (58*d) := by
  by_cases hp : 0 < d
  · have b : JointBound H d (5*d) (38*d) (2^(1*d)) := by simpa using hb
    rw [show 58*d = 4*(5*d) + 38*d by ring]
    exact joint_bound hd (by omega) (by omega) b
  have hd0 : d = 0 := by omega
  subst d
  exact compress_zero hd

#print axioms JointBound.restrict
#print axioms joint_bound
#print axioms joint_linear

end SampleCompression.SeedResearch.Exchange
