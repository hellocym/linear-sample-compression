import SampleCompression
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Finset.Powerset

/-! SC03: compactness (finite character) for labeled sample compression
without side information. The decoder space is the compact product of copies
of the discrete Boolean space. Each realizable finite sample defines a closed
constraint, and finite restrictions give the finite intersection property.
The original conjecture is not assumed or proved here. -/

namespace SampleCompression.Compactness

universe u
variable {X : Type u}

abbrev Decoder (X : Type u) := Sample X → X → Bool

def Restrict (H : Set (X → Bool)) (A : Finset X) : Set (A → Bool) :=
  (fun h : X → Bool => fun x : A => h x) '' H

def sampleEmbed (A : Finset X) : (A × Bool) ↪ (X × Bool) :=
  (⟨Subtype.val, Subtype.val_injective⟩ : A ↪ X).prodMap (Function.Embedding.refl Bool)

noncomputable def pull (A : Finset X) (S : Sample X) : Sample A :=
  S.preimage (sampleEmbed A) (sampleEmbed A).injective.injOn

@[simp] lemma pull_map (A : Finset X) (S : Sample A) :
    pull A (S.map (sampleEmbed A)) = S :=
  Finset.preimage_map (sampleEmbed A) S

lemma map_pull (A : Finset X) (S : Sample X) (hs : ∀ p ∈ S, p.1 ∈ A) :
    (pull A S).map (sampleEmbed A) = S := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_preimage.mp hq
  · intro hp
    let q : A × Bool := (⟨p.1,hs p hp⟩,p.2)
    exact Finset.mem_map.mpr ⟨q,Finset.mem_preimage.mpr hp,rfl⟩

lemma realizable_pull {H : Set (X → Bool)} {A : Finset X} {S : Sample X}
    (hs : Realizable H S) : Realizable (Restrict H A) (pull A S) := by
  obtain ⟨g,hg,hfit⟩ := hs
  refine ⟨fun x : A => g x,⟨g,hg,rfl⟩,?_⟩
  intro x y hxy
  have hmem : sampleEmbed A (x,y) ∈ S := Finset.mem_preimage.mp hxy
  exact hfit x y hmem

lemma vcAtMost_restrict {H : Set (X → Bool)} {d : ℕ}
    (hd : VCAtMost H d) (A : Finset X) : VCAtMost (Restrict H A) d := by
  classical
  intro B hB
  let e : A ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
  have hs : Shatters H (B.map e) := by
    intro b
    obtain ⟨f,⟨g,hg,rfl⟩,hfit⟩ := hB (fun x : A => b x)
    refine ⟨g,hg,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact hfit y hy
  simpa only [Finset.card_map] using hd (B.map e) hs

def Good (S : Sample X) (k : ℕ) : Set (Decoder X) :=
  {D | ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧ Fits (D T) S}

lemma good_closed (S : Sample X) (k : ℕ) : IsClosed (Good S k) := by
  classical
  let keys := S.powerset.filter (fun T => T.card ≤ k)
  have he : Good S k =
      ⋃ T ∈ keys, ⋂ p ∈ S, (fun D : Decoder X => D T p.1) ⁻¹' ({p.2} : Set Bool) := by
    ext D
    simp only [Good,Set.mem_ofPred_eq,Set.mem_iUnion,keys,Finset.mem_filter,
      Finset.mem_powerset,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · rintro ⟨T,hT,hk,hfit⟩
      exact ⟨T,⟨hT,hk⟩,fun p hp => hfit p.1 p.2 hp⟩
    · rintro ⟨T,⟨hT,hk⟩,hfit⟩
      exact ⟨T,hT,hk,fun x y hxy => hfit (x,y) hxy⟩
  rw [he]
  refine isClosed_biUnion_finset fun T _ => isClosed_iInter fun p =>
    isClosed_iInter fun _ => isClosed_singleton.preimage ?_
  exact (continuous_apply p.1).comp (continuous_apply T)

lemma finite_family_good {H : Set (X → Bool)} {k : ℕ}
    (hf : ∀ A : Finset X, Compressible (Restrict H A) k)
    (family : Finset {S : Sample X // Realizable H S}) :
    (⋂ S ∈ family, Good S.val k).Nonempty := by
  classical
  let U : Sample X := family.biUnion fun S => S.val
  let A : Finset X := U.image Prod.fst
  obtain ⟨enc,dec,hok⟩ := hf A
  let D : Decoder X := fun T x => if h : x ∈ A then dec (pull A T) ⟨x,h⟩ else false
  refine ⟨D, Set.mem_iInter.mpr fun S => Set.mem_iInter.mpr fun hS => ?_⟩
  have hs : ∀ p ∈ S.val, p.1 ∈ A := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p,Finset.mem_biUnion.mpr ⟨S,hS,hp⟩,rfl⟩
  obtain ⟨hsub,hcard,hfit⟩ := hok (pull A S.val) (realizable_pull S.property)
  refine ⟨(enc (pull A S.val)).map (sampleEmbed A), ?_, ?_, ?_⟩
  · have hh := (Finset.map_subset_map (f := sampleEmbed A)).mpr hsub
    rw [map_pull A S.val hs] at hh
    exact hh
  · simpa only [Finset.card_map] using hcard
  · intro x y hxy
    have hx : x ∈ A := hs (x,y) hxy
    change D ((enc (pull A S.val)).map (sampleEmbed A)) x = y
    simp only [D,dite_eq_left hx,pull_map]
    exact hfit ⟨x,hx⟩ y (Finset.mem_preimage.mpr hxy)

/-- Uniform finite-restriction bound implies an arbitrary-domain scheme. -/
theorem compressible_of_finite_restrictions {H : Set (X → Bool)} {k : ℕ}
    (hf : ∀ A : Finset X, Compressible (Restrict H A) k) :
    Compressible H k := by
  classical
  obtain ⟨D,hD⟩ := CompactSpace.iInter_nonempty
    (t := fun S : {S : Sample X // Realizable H S} => Good S.val k)
    (fun S => good_closed S.val k) (finite_family_good hf)
  have hchoose : ∀ S, Realizable H S →
      ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧ Fits (D T) S :=
    fun S hs => Set.mem_iInter.mp hD ⟨S,hs⟩
  refine ⟨fun S => if h : Realizable H S then Classical.choose (hchoose S h) else ∅, D, ?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (hchoose S hs)

lemma realizable_map {H : Set (X → Bool)} {A : Finset X} {S : Sample A}
    (hs : Realizable (Restrict H A) S) :
    Realizable H (S.map (sampleEmbed A)) := by
  obtain ⟨f,⟨g,hg,rfl⟩,hfit⟩ := hs
  refine ⟨g,hg,?_⟩
  intro x y hxy
  obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_map.mp hxy
  have ha : (a : X) = x := congrArg Prod.fst he
  have hb : b = y := congrArg Prod.snd he
  simpa only [ha,hb] using hfit a b hab

/-- A global scheme restricts to any finite domain without increasing its size. -/
theorem compressible_restrict {H : Set (X → Bool)} {k : ℕ}
    (hc : Compressible H k) (A : Finset X) :
    Compressible (Restrict H A) k := by
  classical
  obtain ⟨enc,dec,hok⟩ := hc
  refine ⟨fun S => pull A (enc (S.map (sampleEmbed A))),
    fun T x => dec (T.map (sampleEmbed A)) x, ?_⟩
  intro S hS
  obtain ⟨hsub,hcard,hfit⟩ := hok _ (realizable_map hS)
  have hs : ∀ p ∈ enc (S.map (sampleEmbed A)), p.1 ∈ A := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp (hsub hp)
    exact q.1.property
  have hmap := map_pull A (enc (S.map (sampleEmbed A))) hs
  refine ⟨?_,?_,?_⟩
  · apply (Finset.map_subset_map (f := sampleEmbed A)).mp
    rw [hmap]
    exact hsub
  · rw [← Finset.card_map (sampleEmbed A),hmap]
    exact hcard
  · intro x y hxy
    change dec ((pull A (enc (S.map (sampleEmbed A)))).map (sampleEmbed A)) x = y
    rw [hmap]
    have hmem : sampleEmbed A (x,y) ∈ S.map (sampleEmbed A) :=
      Finset.mem_map.mpr ⟨(x,y),hxy,rfl⟩
    exact hfit x y hmem

/-- A fixed-cardinality bound is a finite-character property. -/
theorem compressible_iff_finite_restrictions {H : Set (X → Bool)} {k : ℕ} :
    Compressible H k ↔ ∀ A : Finset X, Compressible (Restrict H A) k :=
  ⟨compressible_restrict, compressible_of_finite_restrictions⟩

/-- Every obstruction to a fixed compression budget has a finite witness. -/
theorem not_compressible_finite_witness {H : Set (X → Bool)} {k : ℕ}
    (hn : ¬ Compressible H k) :
    ∃ A : Finset X, ¬ Compressible (Restrict H A) k := by
  classical
  by_contra h
  apply hn
  apply compressible_of_finite_restrictions
  intro A
  by_contra ha
  exact h ⟨A,ha⟩

def FiniteLinearSampleCompression : Prop :=
  ∃ C : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    VCAtMost H d → Compressible H (C * d)

/-- The original conjecture is equivalent to its finite-domain version. -/
theorem linear_iff_finite :
    LinearSampleCompression.{u} ↔ FiniteLinearSampleCompression.{u} := by
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun X _ H d hd => hC X H d hd⟩
  · rintro ⟨C,hC⟩
    refine ⟨C,fun X H d hd => compressible_of_finite_restrictions ?_⟩
    intro A
    exact hC A inferInstance (Restrict H A) d (vcAtMost_restrict hd A)

#print axioms compressible_of_finite_restrictions
#print axioms compressible_iff_finite_restrictions
#print axioms not_compressible_finite_witness
#print axioms linear_iff_finite
end SampleCompression.Compactness
