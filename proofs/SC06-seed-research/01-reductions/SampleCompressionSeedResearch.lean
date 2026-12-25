import SampleCompressionCombinatorial
import Mathlib.Data.Fintype.Card

/-! SC06-E candidate pool research.
An exact deviation intersection basis is sufficient, but bounded VC alone
does not imply bounded breadth for any baseline. A menu of fixed baselines
with bounded sample-wise disagreements produces candidate pools with a
uniform mass guarantee. The extreme class separates these two approaches.
The general seed-mass conjecture remains open. -/

namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial

universe u
variable {X : Type u}

noncomputable def deviations (base : X → Bool) (S : Sample X) : Sample X :=
  by classical exact S.filter (fun p => p.2 ≠ base p.1)

def Version (H : Set (X → Bool)) (T : Sample X) : Set (X → Bool) :=
  {g | g ∈ H ∧ Fits g T}

/-- A positive/negative label is relative to the chosen baseline. This is an
exact intersection-breadth condition, not assumed to follow from finite VC. -/
def PositiveBreadth (H : Set (X → Bool)) (base : X → Bool) (r : ℕ) : Prop :=
  ∀ S, Realizable H S →
    ∃ T : Sample X, T ⊆ deviations base S ∧ T.card ≤ r ∧
      Version H T = Version H (deviations base S)

noncomputable def closureDecoder (H : Set (X → Bool)) (base : X → Bool)
    (T : Sample X) (x : X) : Bool :=
  by classical exact if ∀ g ∈ Version H T, g x ≠ base x then !base x else base x

lemma closure_fits {H : Set (X → Bool)} {base : X → Bool} {T S : Sample X}
    (hs : Realizable H S)
    (he : Version H T = Version H (deviations base S)) :
    Fits (closureDecoder H base T) S := by
  classical
  obtain ⟨g,hg,hfit⟩ := hs
  intro x b hb
  by_cases hne : b ≠ base x
  · have hi : (x,b) ∈ deviations base S := Finset.mem_filter.mpr ⟨hb,hne⟩
    have hh : ∀ f ∈ Version H T, f x ≠ base x := by
      intro f hf
      rw [he] at hf
      exact (hf.2 x b hi) ▸ hne
    simp only [closureDecoder,ite_eq_left hh]
    cases hbx : base x <;> cases b <;> simp_all
  · have hgv : g ∈ Version H T := by
      rw [he]
      exact ⟨hg,fun y c hc => hfit y c (Finset.mem_filter.mp hc).1⟩
    have hn : ¬ ∀ f ∈ Version H T, f x ≠ base x := by
      intro hh
      exact hh g hgv ((hfit x b hb).trans (not_ne_iff.mp hne))
    simp only [closureDecoder,ite_eq_right hn,not_ne_iff.mp hne]

/-- Explicit side-information-free decoder under a bounded intersection basis. -/
theorem compressible_of_positive_breadth {H : Set (X → Bool)}
    {base : X → Bool} {r : ℕ} (h : PositiveBreadth H base r) :
    Compressible H r := by
  classical
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (h S hs) else ∅,
    closureDecoder H base, ?_⟩
  intro S hs
  simp only [dite_eq_left hs]
  obtain ⟨hsub,hcard,he⟩ := Classical.choose_spec (h S hs)
  exact ⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1,hcard,closure_fits hs he⟩

/-- A bounded intersection basis constructs a seed-indexed singleton pool.
Consequently no further majority steps are needed. -/
theorem seed_mass_of_positive_breadth {H : Set (X → Bool)}
    {base : X → Bool} {r : ℕ} (h : PositiveBreadth H base r) :
    UniformSeedMass H r 0 := by
  classical
  refine ⟨fun T => {closureDecoder H base T}, ?_⟩
  intro S hs
  obtain ⟨T,hsub,hcard,he⟩ := h S hs
  have hfit := closure_fits hs he
  have hv : versions ({closureDecoder H base T} : Finset (X → Bool)) S =
      {closureDecoder H base T} := by
    unfold versions
    apply Finset.filter_eq_self.mpr
    intro f hf
    rwa [Finset.mem_singleton.mp hf]
  refine ⟨T,fun p hp => (Finset.mem_filter.mp (hsub hp)).1,hcard,?_,?_⟩
  · rw [hv,Finset.card_singleton]; decide
  · rw [hv,Finset.card_singleton]; decide

/-- Hypotheses with at most one coordinate of one of their two labels. -/
def SparseAt (b : Bool) (f : X → Bool) : Prop :=
  ∀ x y, f x = b → f y = b → x = y

def ExtremeClass (X : Type u) : Set (X → Bool) :=
  {f | ∃ b : Bool, SparseAt b f}

lemma bool_ne_not (b : Bool) : b ≠ !b := by
  cases b <;> decide

lemma extreme_const (b : Bool) :
    (fun _ : X => b) ∈ ExtremeClass X := by
  refine ⟨!b,?_⟩
  intro x y hx _
  exact (bool_ne_not b hx).elim

lemma extreme_exception (a : X) (b : Bool) [DecidableEq X] :
    (fun x : X => if x=a then !b else b) ∈ ExtremeClass X := by
  refine ⟨!b,?_⟩
  intro x y hx hy
  have hx' : x=a := by
    by_contra h
    simp only [ite_eq_right h] at hx
    exact bool_ne_not b hx
  have hy' : y=a := by
    by_contra h
    simp only [ite_eq_right h] at hy
    exact bool_ne_not b hy
  exact hx'.trans hy'.symm

/-- No four points can be shattered: two 0s and two 1s would be required. -/
theorem extreme_vcAtMost_three : VCAtMost (ExtremeClass X) 3 := by
  classical
  intro A hA
  by_contra hn
  have htwo : 2 ≤ A.card := by omega
  obtain ⟨B,hB,hcard⟩ := Finset.exists_subset_card_eq htwo
  have hc : 2 ≤ (A \ B).card := by
    rw [Finset.card_sdiff_of_subset hB,hcard]
    omega
  let lab (x : X) : Bool := decide (x ∈ B)
  obtain ⟨f,hf,hfit⟩ := hA lab
  obtain ⟨b,hsparse⟩ := hf
  cases b
  · have hle : (A \ B).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxA,hxB⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyA,hyB⟩ := Finset.mem_sdiff.mp hy
      apply hsparse x y
      · rw [hfit x hxA]; simp [lab,hxB]
      · rw [hfit y hyA]; simp [lab,hyB]
    omega
  · have hle : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      apply hsparse x y
      · rw [hfit x (hB hx)]; simp [lab,hx]
      · rw [hfit y (hB hy)]; simp [lab,hy]
    omega

/-- For any baseline, even one outside the class, intersection-basis size
can grow with the domain while VC dimension remains at most three. -/
theorem extreme_not_positive_breadth [Fintype X] (base : X → Bool) (r : ℕ)
    (hn : 2*r+1 ≤ Fintype.card X) :
    ¬ PositiveBreadth (ExtremeClass X) base r := by
  classical
  intro h
  have hpart : ((Finset.univ : Finset X).filter (fun x => base x = true)).card +
      (Finset.univ.filter (fun x => base x ≠ true)).card = Fintype.card X := by
    simpa only [Finset.card_univ] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset X)) (fun x => base x = true)
  have hchoice : ∃ b : Bool,
      r < ((Finset.univ : Finset X).filter fun x => base x ≠ b).card := by
    by_cases hh : r < ((Finset.univ : Finset X).filter fun x => base x ≠ true).card
    · exact ⟨true,hh⟩
    · refine ⟨false,?_⟩
      have ht : (Finset.univ : Finset X).filter (fun x => base x = true) =
          Finset.univ.filter (fun x => base x ≠ false) := by
        ext x
        cases hx : base x <;> simp [hx]
      rw [← ht]
      have hh' : ((Finset.univ : Finset X).filter fun x => base x ≠ true).card ≤ r :=
        Nat.le_of_not_gt hh
      omega
  obtain ⟨b,hb⟩ := hchoice
  let P : Finset X := Finset.univ.filter fun x => base x ≠ b
  let e : X ↪ (X × Bool) := ⟨fun x => (x,b),fun x y he => congrArg Prod.fst he⟩
  let S : Sample X := P.map e
  have hpS : ∀ p ∈ S, p.2 = b ∧ p.2 ≠ base p.1 := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨rfl,(Finset.mem_filter.mp hx).2.symm⟩
  have hr : Realizable (ExtremeClass X) S :=
    ⟨fun _ => b,extreme_const b,fun x y hxy => (hpS (x,y) hxy).1.symm⟩
  have hdev : deviations base S = S := by
    unfold deviations
    exact Finset.filter_eq_self.mpr fun p hp => (hpS p hp).2
  obtain ⟨T,hsub,hcard,heq⟩ := h S hr
  rw [hdev] at hsub heq
  have hScard : r < S.card := by simpa only [S,Finset.card_map,P] using hb
  have hnsub : ¬ S ⊆ T := fun hh => (not_lt_of_ge (Finset.card_le_card hh |>.trans hcard)) hScard
  obtain ⟨⟨x,c⟩,hx,hnot⟩ := Finset.not_subset.mp hnsub
  have hcb : c=b := (hpS (x,c) hx).1
  subst c
  let g (y : X) := if y=x then !b else b
  have hgf : Fits g T := by
    intro y c hc
    have hc' : c=b := (hpS (y,c) (hsub hc)).1
    subst c
    have hne : y ≠ x := by
      intro hy
      subst y
      exact hnot hc
    simp [g,hne]
  have hgm : g ∈ Version (ExtremeClass X) T := ⟨extreme_exception x b,hgf⟩
  rw [heq] at hgm
  have hbad : (!b) = b := by simpa [g] using hgm.2 x b hx
  exact bool_ne_not b hbad.symm

theorem bounded_vc_not_bounded_breadth (r : ℕ) :
    ∃ (X : Type) (H : Set (X → Bool)),
      VCAtMost H 3 ∧ ∀ base : X → Bool, ¬ PositiveBreadth H base r := by
  refine ⟨Fin (2*r+1),ExtremeClass _,extreme_vcAtMost_three,fun base => ?_⟩
  apply extreme_not_positive_breadth
  simp

/-- A finite collection of baselines covers realizable samples up to r
disagreements. The class of baselines has at most 2^t members. -/
def BoundedDisagreementCover (H : Set (X → Bool)) (r t : ℕ) : Prop :=
  ∃ B : Finset (X → Bool), B.card ≤ 2^t ∧ ∀ S, Realizable H S →
    ∃ base ∈ B, (deviations base S).card ≤ r

noncomputable def writeKey (base : X → Bool) (K : Sample X) (x : X) : Bool :=
  by classical exact if (x,true) ∈ K then true else
    if (x,false) ∈ K then false else base x

lemma write_deviations_fits {H : Set (X → Bool)} {S : Sample X}
    (hr : Realizable H S) (base : X → Bool) :
    Fits (writeKey base (deviations base S)) S := by
  classical
  obtain ⟨g,_,hg⟩ := hr
  intro x y hy
  let K := deviations base S
  have hcorrect : ∀ b, (x,b) ∈ K → b = y := by
    intro b hb
    exact (hg x b (Finset.mem_filter.mp hb).1).symm.trans (hg x y hy)
  by_cases hne : y ≠ base x
  · have hk : (x,y) ∈ K := Finset.mem_filter.mpr ⟨hy,hne⟩
    cases y
    · have hn : (x,true) ∉ K := fun h => by
        have hh := hcorrect true h
        contradiction
      simp only [writeKey, K, ite_eq_right hn, ite_eq_left hk]
    · simp only [writeKey, K, ite_eq_left hk]
  · have hn : ∀ b, (x,b) ∉ K := by
      intro b hb
      exact (Finset.mem_filter.mp hb).2 ((hcorrect b hb).trans (not_ne_iff.mp hne))
    simp only [writeKey, K, ite_eq_right (hn true), ite_eq_right (hn false),
      not_ne_iff.mp hne]

/-- Construct a candidate pool by applying the seed labels to every fixed
baseline in a small menu. Does not require knowing the original sample. -/
theorem seed_mass_of_bounded_cover {H : Set (X → Bool)} {r t : ℕ}
    (h : BoundedDisagreementCover H r t) : UniformSeedMass H r t := by
  classical
  obtain ⟨B,hB,hcover⟩ := h
  let pool (T : Sample X) := B.image (fun base => writeKey base T)
  refine ⟨pool,?_⟩
  intro S hS
  obtain ⟨base,hb,hr⟩ := hcover S hS
  let K := deviations base S
  have hmem : writeKey base K ∈ versions (pool K) S :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨base,hb,rfl⟩,
      write_deviations_fits hS base⟩
  have hp : 0 < (versions (pool K) S).card := Finset.card_pos.mpr ⟨_,hmem⟩
  refine ⟨K,Finset.filter_subset _ _,hr,hp,?_⟩
  calc
    (pool K).card ≤ B.card := Finset.card_image_le
    _ ≤ 2^t := hB
    _ = 2^t*1 := by simp
    _ ≤ 2^t*(versions (pool K) S).card := Nat.mul_le_mul_left _ hp

/-- Two constant baselines solve the extreme class's candidate-pool problem,
even though no single baseline has bounded exact intersection breadth. -/
theorem extreme_bounded_cover : BoundedDisagreementCover (ExtremeClass X) 1 1 := by
  classical
  let B : Finset (X → Bool) := {fun _ => false,fun _ => true}
  refine ⟨B, ?_,?_⟩
  · calc
      B.card ≤ ({fun _ : X => true} : Finset (X → Bool)).card + 1 :=
        Finset.card_insert_le _ _
      _ = 2^1 := by simp
  · intro S hS
    obtain ⟨g,⟨b,hsparse⟩,hfit⟩ := hS
    refine ⟨fun _ => !b,?_,?_⟩
    · cases b <;> simp [B]
    · apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨hpS,hpne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqS,hqne⟩ := Finset.mem_filter.mp hq
      have hp' : p.2 = b := by cases b <;> cases h : p.2 <;> simp_all
      have hq' : q.2 = b := by cases b <;> cases h : q.2 <;> simp_all
      have hcoord : p.1 = q.1 :=
        hsparse p.1 q.1 ((hfit p.1 p.2 hpS).trans hp') ((hfit q.1 q.2 hqS).trans hq')
      exact Prod.ext hcoord (hp'.trans hq'.symm)

theorem extreme_seed_mass : UniformSeedMass (ExtremeClass X) 1 1 :=
  seed_mass_of_bounded_cover extreme_bounded_cover

#print axioms seed_mass_of_bounded_cover
#print axioms extreme_seed_mass
#print axioms compressible_of_positive_breadth
#print axioms seed_mass_of_positive_breadth
#print axioms extreme_vcAtMost_three
#print axioms bounded_vc_not_bounded_breadth
end SampleCompression.SeedResearch
