import SampleCompressionVCOne
import SampleCompressionSideInformation

/-! SC06-E recursive dimension-halving research.
A fixed family of lower-dimensional pools indexed by short labeled seeds
would suffice to obtain linear labeled-example and side-information budgets.
The halving premise and general bit-elimination premise remain explicit.
A VC-dimension-two obstruction defeats raw version-space conditioning;
the bounded-support class itself admits adaptive singleton pools. -/

namespace SampleCompression.DimensionHalving

universe u
variable {X : Type u}
open SampleCompression.SideInformation

/-- Fixed indexed family of lower-dimensional classes, selected by a short
labeled seed that itself must be a subset of the original sample. -/
def ReduceBySeed (H : Set (X → Bool)) (r q : ℕ) : Prop :=
  ∃ pool : Sample X → Set (X → Bool),
    (∀ K, VCAtMost (pool K) q) ∧
    (∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S)

def UniformHalving : Prop :=
  ∃ A : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ),
    1 < d → VCAtMost H d → ReduceBySeed H (A*d) (d/2)

def LinearWithBits : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ), VCAtMost H d →
    ∃ k b : ℕ, k+b ≤ C*d ∧ SideCompressible H k b

noncomputable def markedRank (U : Sample X) (k b : ℕ) (hU : U.card ≤ k) :
    ((↥U.powerset × ↥U.powerset) × Fin (2^b)) ↪ Fin (2^(2*k+b)) := by
  classical
  have he : Fintype.card ((↥U.powerset × ↥U.powerset) × Fin (2^b)) ≤ 2^(2*k+b) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Finset.card_powerset,
      Fintype.card_fin,← Nat.pow_add,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb he)

local instance markNonempty (U : Sample X) (b : ℕ) :
    Nonempty ((↥U.powerset × ↥U.powerset) × Fin (2^b)) :=
  ⟨((⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩,
     ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩),⟨0,Nat.pow_pos (by decide)⟩)⟩

theorem side_of_compressible {H : Set (X → Bool)} {k : ℕ}
    (h : Compressible H k) : SideCompressible H k 0 := by
  obtain ⟨enc,dec,hok⟩ := h
  exact ⟨fun S => (enc S,⟨0,by decide⟩),fun U => dec U.1,hok⟩

theorem side_mono {H : Set (X → Bool)} {k b l c : ℕ}
    (h : SideCompressible H k b) (hk : k ≤ l) (hb : b ≤ c) :
    SideCompressible H l c := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  let emb : Fin (2^b) ↪ Fin (2^c) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) hb)
  let read (U : Sample X × Fin (2^c)) : X → Bool :=
    if h : U.2.val < 2^b then dec (U.1,⟨U.2.val,h⟩) else fun _ => false
  refine ⟨fun S => ((enc S).1,emb (enc S).2),read,?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨hsub,hcard.trans hk,?_⟩
  have hh : (emb (enc S).2).val < 2^b := (enc S).2.isLt
  have he : (⟨(emb (enc S).2).val,hh⟩ : Fin (2^b)) = (enc S).2 := Fin.ext rfl
  change Fits (read ((enc S).1,emb (enc S).2)) S
  simp only [read,dite_eq_left hh,he]
  exact hfit

/-- Preserve a seed, a recursive compression key and the recursive side
symbol. The union costs at most r+k examples, and the subset markers cost
at most 2*(r+k) bits in addition to b. -/
theorem compose_side {H : Set (X → Bool)} {r k b : ℕ}
    (pool : Sample X → Set (X → Bool))
    (hseed : ∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S)
    (hpool : ∀ K, SideCompressible (pool K) k b) :
    SideCompressible H (r+k) (2*(r+k)+b) := by
  classical
  choose enc dec hok using hpool
  let seed (S : Sample X) : Sample X :=
    if hS : Realizable H S then Classical.choose (hseed S hS) else ∅
  let make (S : Sample X) : Sample X × Fin (2^(2*(r+k)+b)) :=
    let K := seed S
    let Q := enc K S
    let U := K ∪ Q.1
    if hU : U.card ≤ r+k then
      (U,markedRank U (r+k) b hU
        ((⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
          ⟨Q.1,Finset.mem_powerset.mpr Finset.subset_union_right⟩),Q.2))
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  let read (Z : Sample X × Fin (2^(2*(r+k)+b))) : X → Bool :=
    if hU : Z.1.card ≤ r+k then
      let P := Function.invFun (markedRank Z.1 (r+k) b hU) Z.2
      dec P.1.1.val (P.1.2.val,P.2)
    else fun _ => false
  refine ⟨make,read,?_⟩
  intro S hS
  let K := seed S
  let Q := enc K S
  let U := K ∪ Q.1
  have hK : K ⊆ S ∧ K.card ≤ r ∧ Realizable (pool K) S := by
    simpa only [K,seed,dite_eq_left hS] using Classical.choose_spec (hseed S hS)
  obtain ⟨hqsub,hqcard,hqfit⟩ := hok K S hK.2.2
  have hU : U.card ≤ r+k :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hK.2.1 hqcard)
  let p : (↥U.powerset × ↥U.powerset) × Fin (2^b) :=
    ((⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
      ⟨Q.1,Finset.mem_powerset.mpr Finset.subset_union_right⟩),Q.2)
  have hm : make S = (U,markedRank U (r+k) b hU p) := by
    simp [make,K,Q,U,p,hU]
  have hread : read (make S) = dec K Q := by
    rw [hm]
    dsimp only [read]
    rw [dite_eq_left hU]
    rw [Function.leftInverse_invFun (markedRank U (r+k) b hU).injective p]
  rw [hm]
  refine ⟨Finset.union_subset hK.1 hqsub,hU,?_⟩
  rw [← hm,hread]
  exact hqfit

/-- A uniform linear-cost halving lemma suffices for a linear total budget.
The factor-two geometric decrease keeps the per-level marker bits linear. -/
theorem linearBits_of_halving (hh : UniformHalving.{u}) : LinearWithBits.{u} := by
  obtain ⟨A,hA⟩ := hh
  let a := A+1
  refine ⟨10*a,?_⟩
  intro X H d hd
  have main : ∀ (d : ℕ) (G : Set (X → Bool)), VCAtMost G d →
      SideCompressible G (2*a*d) (8*a*d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro G hg
      by_cases hz : d=0
      · subst d
        simpa only [Nat.mul_zero] using side_of_compressible (compress_zero hg)
      by_cases hone : d=1
      · subst d
        have h1 : 1 ≤ 2*a*1 := by dsimp [a]; omega
        exact side_mono (side_of_compressible (VCOne.compress_one hg)) h1 (Nat.zero_le _)
      have htwo : 1 < d := by omega
      have hlt : d/2 < d := by omega
      obtain ⟨pool,hvc,hseed⟩ := hA X G d htwo hg
      have hpool : ∀ K, SideCompressible (pool K) (2*a*(d/2)) (8*a*(d/2)) :=
        fun K => ih (d/2) hlt (pool K) (hvc K)
      have hs := compose_side pool hseed hpool
      have hhalf : 2*(d/2) ≤ d := by omega
      have ha : A ≤ a := by simp [a]
      have hr : A*d ≤ a*d := Nat.mul_le_mul_right d ha
      have hk : 2*a*(d/2) ≤ a*d := calc
        2*a*(d/2) = a*(2*(d/2)) := by ring
        _ ≤ a*d := Nat.mul_le_mul_left a hhalf
      have hsum : A*d+2*a*(d/2) ≤ 2*a*d := calc
        _ ≤ a*d+a*d := Nat.add_le_add hr hk
        _ = _ := by ring
      have hb : 8*a*(d/2) ≤ 4*a*d := calc
        8*a*(d/2) = (4*a)*(2*(d/2)) := by ring
        _ ≤ (4*a)*d := Nat.mul_le_mul_left (4*a) hhalf
      have hmark : 2*(A*d+2*a*(d/2)) ≤ 4*a*d := calc
        _ ≤ 2*(2*a*d) := Nat.mul_le_mul_left 2 hsum
        _ = _ := by ring
      have hbits : 2*(A*d+2*a*(d/2))+8*a*(d/2) ≤ 8*a*d := calc
        _ ≤ 4*a*d+4*a*d := Nat.add_le_add hmark hb
        _ = _ := by ring
      exact side_mono hs hsum hbits
  exact ⟨2*a*d,8*a*d,by calc
      2*a*d+8*a*d = 10*a*d := by ring
      _ ≤ _ := le_rfl,main d H hd⟩

/-- Applying the separate side-information-elimination proposition yields the
original no-bits, unordered labeled compression conjecture. -/
theorem linear_of_halving (hh : UniformHalving.{u}) (hbits : BitElimination.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨C,hC⟩ := linearBits_of_halving hh
  refine ⟨9*C+3,?_⟩
  intro X H d hd
  by_cases hz : d=0
  · subst d
    simpa only [Nat.mul_zero] using compress_zero hd
  obtain ⟨k,b,hkb,h⟩ := hC X H d hd
  apply compressible_mono (eliminate_all hbits h)
  have h₁ : 9*k+3*b+3 ≤ 9*(C*d)+3 := by omega
  calc
    9*k+3*b+3 ≤ 9*(C*d)+3 := h₁
    _ ≤ 9*(C*d)+3*d := by omega
    _ = (9*C+3)*d := by ring

/-- Binary classifiers with at most d positive coordinates, expressed without
assuming the domain finite. -/
def SmallSupport (X : Type u) (d : ℕ) : Set (X → Bool) :=
  {f | ∀ A : Finset X, (∀ x ∈ A, f x = true) → A.card ≤ d}

def Conditioned (H : Set (X → Bool)) (K : Sample X) : Set (X → Bool) :=
  {f | f ∈ H ∧ Fits f K}

theorem smallSupport_vc (d : ℕ) : VCAtMost (SmallSupport X d) d := by
  intro A hA
  obtain ⟨f,hf,hfit⟩ := hA (fun _ => true)
  exact hf A hfit

noncomputable def positives (S : Sample X) : Sample X :=
  by classical exact S.filter fun p => p.2 = true

noncomputable def positiveDecoder (K : Sample X) (x : X) : Bool :=
  by classical exact decide ((x,true) ∈ K)

lemma support_positive_card {d : ℕ} {S : Sample X} {g : X → Bool}
    (hg : g ∈ SmallSupport X d) (hfit : Fits g S) :
    (positives S).card ≤ d := by
  classical
  let K := positives S
  have hinj : Set.InjOn Prod.fst (↑K : Set (X × Bool)) := by
    intro p hp q hq he
    have hp' : p.2 = true := (Finset.mem_filter.mp hp).2
    have hq' : q.2 = true := (Finset.mem_filter.mp hq).2
    exact Prod.ext he (hp'.trans hq'.symm)
  have hcard : (K.image Prod.fst).card = K.card := Finset.card_image_of_injOn hinj
  have hone : ∀ x ∈ K.image Prod.fst, g x = true := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpS,hptrue⟩ := Finset.mem_filter.mp hp
    exact (hfit p.1 p.2 hpS).trans hptrue
  have hle := hg (K.image Prod.fst) hone
  rwa [hcard] at hle

lemma positiveDecoder_fits {H : Set (X → Bool)} {S : Sample X}
    (hr : Realizable H S) : Fits (positiveDecoder (positives S)) S := by
  classical
  obtain ⟨g,_,hfit⟩ := hr
  intro x y hy
  cases y
  · have hn : (x,true) ∉ positives S := by
      intro hp
      have he : false = true :=
        (hfit x false hy).symm.trans (hfit x true (Finset.mem_filter.mp hp).1)
      contradiction
    simp [positiveDecoder,hn]
  · have hp : (x,true) ∈ positives S := Finset.mem_filter.mpr ⟨hy,rfl⟩
    simp [positiveDecoder,hp]

lemma singleton_vc_zero (h : X → Bool) : VCAtMost ({h} : Set (X → Bool)) 0 := by
  classical
  intro A hA
  by_contra hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨g,hg,hfit⟩ := hA (fun x => !h x)
  have he := Set.mem_singleton_iff.mp hg
  subst g
  have hh : h x = !(h x) := hfit x hx
  cases hv : h x <;> simp [hv] at hh

/-- Adaptive, improper singleton pool solves bounded-support classes. -/
theorem support_reduces_to_zero (d : ℕ) :
    ReduceBySeed (SmallSupport X d) d 0 := by
  refine ⟨fun K => {positiveDecoder K},fun K => singleton_vc_zero _,?_⟩
  intro S hS
  obtain ⟨g,hg,hfit⟩ := hS
  refine ⟨positives S, ?_,support_positive_card hg hfit,?_⟩
  · classical
    exact Finset.filter_subset _ _
  · exact ⟨positiveDecoder (positives S),rfl,positiveDecoder_fits (H := SmallSupport X d) ⟨g,hg,hfit⟩⟩

/-- For VC dimension at most 2, a fixed-size seed of all-negative examples may
leave the full VC dimension unchanged if the pool is the raw version space.
This rules out the naive implementation of the halving hypothesis. -/
theorem support_conditioning_obstruction [Fintype X] (r : ℕ)
    (hn : r+2 ≤ Fintype.card X) :
    ∃ S : Sample X, Realizable (SmallSupport X 2) S ∧
      ∀ K : Sample X, K ⊆ S → K.card ≤ r →
        ¬ VCAtMost (Conditioned (SmallSupport X 2) K) 1 := by
  classical
  let e : X ↪ (X × Bool) := ⟨fun x => (x,false),fun x y h => congrArg Prod.fst h⟩
  let S : Sample X := Finset.univ.map e
  have hS : ∀ p ∈ S, p.2 = false := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hp
    rfl
  have hz : (fun _ : X => false) ∈ SmallSupport X 2 := by
    intro A h
    have ha : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hh := h x hx
      contradiction
    simp [ha]
  refine ⟨S,⟨fun _ => false,hz,fun x y hxy => (hS (x,y) hxy).symm⟩,?_⟩
  intro K hKS hk hvc
  let P : Finset X := K.image Prod.fst
  have hp : P.card ≤ r := Finset.card_image_le.trans hk
  have hcard : 2 ≤ ((Finset.univ : Finset X) \ P).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P),Finset.card_univ]
    omega
  obtain ⟨B,hB,hBcard⟩ := Finset.exists_subset_card_eq hcard
  have hsh : Shatters (Conditioned (SmallSupport X 2) K) B := by
    intro b
    let f (x : X) := if x ∈ B then b x else false
    have hf : f ∈ SmallSupport X 2 := by
      intro A hA
      have hAB : A ⊆ B := by
        intro x hx
        by_contra hnot
        have he := hA x hx
        simp [f,hnot] at he
      exact (Finset.card_le_card hAB).trans_eq hBcard
    have hfit : Fits f K := by
      intro x y hxy
      have hxP : x ∈ P := Finset.mem_image.mpr ⟨(x,y),hxy,rfl⟩
      have hnot : x ∉ B := fun hxB => (Finset.mem_sdiff.mp (hB hxB)).2 hxP
      simp only [f,ite_eq_right hnot]
      exact (hS (x,y) (hKS hxy)).symm
    exact ⟨f,⟨hf,hfit⟩,fun x hx => by simp [f,hx]⟩
  have hle := hvc B hsh
  omega

/-- Arbitrary fixed-size seed budget cannot make raw conditioning a universal
dimension-halving rule, already at VC dimension two. -/
theorem raw_conditioning_cannot_halve (r : ℕ) :
    ∃ (X : Type) (H : Set (X → Bool)) (S : Sample X),
      VCAtMost H 2 ∧ Realizable H S ∧
      ∀ K : Sample X, K ⊆ S → K.card ≤ r → ¬ VCAtMost (Conditioned H K) 1 := by
  obtain ⟨S,hS,hbad⟩ := support_conditioning_obstruction (X := Fin (r+2)) r (by simp)
  exact ⟨Fin (r+2),SmallSupport _ 2,S,smallSupport_vc 2,hS,hbad⟩

#print axioms support_reduces_to_zero
#print axioms raw_conditioning_cannot_halve
#print axioms compose_side
#print axioms linearBits_of_halving
#print axioms linear_of_halving
end SampleCompression.DimensionHalving
