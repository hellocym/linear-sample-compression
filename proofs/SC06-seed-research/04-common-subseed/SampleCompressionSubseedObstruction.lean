import SampleCompressionOrientedLearner

/-! An explicit family, not a probabilistic existence argument. The left
vertices are omitted sets of at most k coordinates, the right vertices are
k*k+1 coordinates. Each cross edge points toward its learner's error. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u

abbrev OmitCoord (k : ℕ) := Fin (k*k+1)
abbrev OmitSet (k : ℕ) := {A : Finset (OmitCoord k) // A.card ≤ k}
abbrev OmitVertex (k : ℕ) := Sum (OmitSet k) (OmitCoord k)

def omitSide {k : ℕ} : OmitVertex k → Bool
  | .inl _ => false
  | .inr _ => true

def omitEdge {k : ℕ} : OmitVertex k → OmitVertex k → Bool
  | .inl A, .inr y => decide (y ∉ A.val)
  | .inr y, .inl A => decide (y ∈ A.val)
  | _, _ => false

theorem omit_oriented (k : ℕ) : OrientedErrors (@omitSide k) (@omitEdge k) := by
  constructor
  · intro x y h
    cases x <;> cases y <;> simp_all [omitSide,omitEdge]
  · intro x y h
    cases x <;> cases y <;> simp_all [omitEdge]

def omittedPart {k : ℕ} : OmitVertex k → Finset (OmitCoord k)
  | .inl A => A.val
  | .inr _ => ∅

def omitRightPart {k : ℕ} : OmitVertex k → Finset (OmitCoord k)
  | .inl _ => ∅
  | .inr y => {y}

theorem omit_common_error (k : ℕ) : CommonError (@omitSide k) (@omitEdge k) k := by
  classical
  intro T hT b hb
  cases b
  · let U := T.biUnion omittedPart
    have hU : U.card ≤ k*k := by
      calc
        _ ≤ ∑ x ∈ T, (omittedPart x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ T, k := by
          apply Finset.sum_le_sum
          intro x _
          cases x with
          | inl A => exact A.property
          | inr y => simp [omittedPart]
        _ = T.card*k := by simp
        _ ≤ k*k := Nat.mul_le_mul_right _ hT
    have hex : ∃ y : OmitCoord k, y ∉ U := by
      by_contra hn
      push Not at hn
      have hcard := Finset.card_le_card (show Finset.univ ⊆ U from fun x _ => hn x)
      rw [Finset.card_univ,Fintype.card_fin] at hcard
      omega
    obtain ⟨y,hy⟩ := hex
    refine ⟨Sum.inr y,?_⟩
    intro x hx
    cases x with
    | inl A =>
      have hn : y ∉ A.val := fun ha =>
        hy (Finset.mem_biUnion.mpr ⟨Sum.inl A,hx,ha⟩)
      simp [omitEdge,hn]
    | inr z =>
      have h := hb _ hx
      simp [omitSide] at h
  · let U := T.biUnion omitRightPart
    have hU : U.card ≤ k := by
      calc
        _ ≤ ∑ x ∈ T, (omitRightPart x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ T, 1 := by
          apply Finset.sum_le_sum
          intro x _
          cases x <;> simp [omitRightPart]
        _ = T.card := by simp
        _ ≤ k := hT
    let A : OmitSet k := ⟨U,hU⟩
    refine ⟨Sum.inl A,?_⟩
    intro x hx
    cases x with
    | inl Z =>
      have h := hb _ hx
      simp [omitSide] at h
    | inr y =>
      have hy : y ∈ A.val := Finset.mem_biUnion.mpr ⟨Sum.inr y,hx,Finset.mem_singleton_self _⟩
      simp [omitEdge,hy]

/-- A concept class of exactly the two constant Boolean functions. -/
def ConstantClass (X : Type u) : Set (X → Bool) :=
  {g | ∃ b : Bool, ∀ x, g x = b}

theorem constantClass_vc_one (X : Type u) : VCAtMost (ConstantClass X) 1 := by
  classical
  intro A hA
  by_contra hn
  have hcard : 1 < A.card := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨g,⟨b,hb⟩,hg⟩ := hA (fun z => decide (z=x))
  have h1 : g x=true := by simpa using hg x hx
  have h2 : g y=false := by simpa [Ne.symm hxy] using hg y hy
  have hh := (hb x).trans (hb y).symm
  rw [h1,h2] at hh
  contradiction

theorem constantClass_shatters_singleton {X : Type u} (x : X) :
    Shatters (ConstantClass X) {x} := by
  intro b
  refine ⟨fun _ => b x,⟨b x,fun _ => rfl⟩,?_⟩
  intro y hy
  rw [Finset.mem_singleton.mp hy]

theorem constantClass_full_realizable (X : Type u) [Fintype X] :
    Realizable (ConstantClass X) (allTrueSample X) := by
  classical
  refine ⟨fun _ => true,⟨true,fun _ => rfl⟩,?_⟩
  intro x b hb
  obtain ⟨y,_,he⟩ := Finset.mem_image.mp hb
  exact (Prod.mk.inj he).2

/-- The learner is deterministic: every training set has exactly one output.
On a singleton it predicts the supplied label except along outgoing errors.
On all other training sets its output is the constant false classifier. -/
noncomputable def onePointLearner {X : Type u} (e : X → X → Bool)
    (T : Sample X) : Finset (X → Bool) := by
  classical
  exact if T.card=1 then T.image (fun p y => if e p.1 y then !p.2 else p.2)
    else {fun _ => false}

theorem onePointLearner_card {X : Type u} (e : X → X → Bool) (T : Sample X) :
    (onePointLearner e T).card=1 := by
  classical
  unfold onePointLearner
  split
  · rename_i h
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h
    simp
  · simp

theorem onePointLearner_singleton {X : Type u} (e : X → X → Bool) (p : X × Bool) :
    onePointLearner e {p} = {fun y => if e p.1 y then !p.2 else p.2} := by
  classical
  simp [onePointLearner]

noncomputable def sampleCoords {X : Type u} (K : Sample X) : Finset X :=
  by classical exact K.image Prod.fst

theorem onePointLearner_pool_subset {X : Type u} [Fintype X] (e : X → X → Bool)
    {K : Sample X} (hK : K ⊆ allTrueSample X) :
    subseedPool (onePointLearner e) K ⊆ orientedPool e (sampleCoords K) := by
  classical
  intro g hg
  obtain ⟨T,hT,hgT⟩ := mem_subseedPool_iff.mp hg
  unfold orientedPool
  unfold onePointLearner at hgT
  split at hgT
  · obtain ⟨p,hp,rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq (X → Bool)) _ _ _).mp hgT
    have hpK : p ∈ K := hT hp
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp (hK hpK)
    subst p
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨x,?_,?_⟩
    · unfold sampleCoords
      exact (@Finset.mem_image _ _ (Classical.decEq X) _ _ _).mpr ⟨(x,true),hpK,rfl⟩
    · funext y
      cases e x y <;> rfl
  · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hgT))

/-- The guarantee is about the actual decoder output, and applies to any
weighted constant-label sample, not just the full domain. -/
theorem onePointLearner_weighted {X : Type u} [Fintype X] {side : X → Bool}
    {e : X → X → Bool} (he : OrientedErrors side e) (S : Sample X)
    (b : Bool) (w : X → ℕ) (hw : 0 < ∑ x, w x)
    (hs : ∀ x, 0 < w x → (x,b) ∈ S) :
    ∃ T : Sample X, T ⊆ S ∧ T.card = 1 ∧ ∃ g ∈ onePointLearner e T,
      4*(∑ x, if g x=b then 0 else w x) ≤ ∑ x, w x := by
  classical
  obtain ⟨x,hx,herr⟩ := oriented_weighted_weak he w hw
  refine ⟨{(x,b)},Finset.singleton_subset_iff.mpr (hs x hx),by simp,
    fun y => if e x y then !b else b, ?_,?_⟩
  · rw [onePointLearner_singleton]
    exact Finset.mem_singleton_self _
  · have h : (∑ y, if (if e x y then !b else b)=b then 0 else w y) = errMass e w x := by
      unfold errMass
      apply Finset.sum_congr rfl
      intro y _
      cases b <;> cases e x y <;> simp
    rw [h]
    exact herr

/-- For each k there is a VC-at-most-one class and deterministic one-point
learner with the weighted 3/4 guarantee, but every common seed of k points
fails even the weaker unweighted-subset criterion. -/
theorem arbitrarily_bad_common_subseed (k : ℕ) :
    let X := OmitVertex k
    let e := @omitEdge k
    VCAtMost (ConstantClass X) 1 ∧
    Shatters (ConstantClass X) {Sum.inr (0 : OmitCoord k)} ∧
    Realizable (ConstantClass X) (allTrueSample X) ∧
    (∀ T : Sample X, (onePointLearner e T).card=1) ∧
    (∀ (S : Sample X) (b : Bool) (w : X → ℕ), 0 < ∑ x, w x →
      (∀ x, 0 < w x → (x,b) ∈ S) →
      ∃ T : Sample X, T ⊆ S ∧ T.card = 1 ∧ ∃ g ∈ onePointLearner e T,
        4*(∑ x, if g x=b then 0 else w x) ≤ ∑ x, w x) ∧
    ∀ K : Sample X, K ⊆ allTrueSample X → K.card ≤ k →
      ¬ WeakOn (subseedPool (onePointLearner e) K) (allTrueSample X) := by
  classical
  dsimp only
  refine ⟨constantClass_vc_one _,constantClass_shatters_singleton _,constantClass_full_realizable _,
    onePointLearner_card _,onePointLearner_weighted (omit_oriented k),?_⟩
  intro K hK hKr hw
  have hsub := onePointLearner_pool_subset (@omitEdge k) hK
  have hcoord : (sampleCoords K).card ≤ k := by
    unfold sampleCoords
    exact (@Finset.card_image_le _ _ _ _ (Classical.decEq (OmitVertex k))).trans hKr
  apply no_small_oriented_pool_weakOn (omit_common_error k) (sampleCoords K) hcoord
  intro T hT
  obtain ⟨g,hg,hgc⟩ := hw T hT
  exact ⟨g,hsub hg,hgc⟩

#print axioms omit_common_error
#print axioms onePointLearner_card
#print axioms onePointLearner_weighted
#print axioms arbitrarily_bad_common_subseed
end SampleCompression.SeedResearch
