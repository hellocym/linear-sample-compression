import AtMost
import Unordered
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Labeled sample compression without side information.
The decoder may output a classifier outside H. No computability is assumed. -/
namespace ProjectSampleCompression

universe u
variable {X : Type u}

abbrev Sample (X : Type u) := Finset (X × Bool)

def Fits (h : X → Bool) (S : Sample X) : Prop :=
  ∀ x y, (x, y) ∈ S → h x = y

def Realizable (H : Set (X → Bool)) (S : Sample X) : Prop :=
  ∃ h ∈ H, Fits h S

def Shatters (H : Set (X → Bool)) (A : Finset X) : Prop :=
  ∀ b : X → Bool, ∃ h ∈ H, ∀ x ∈ A, h x = b x

def VCAtMost (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ A : Finset X, Shatters H A → A.card ≤ d

def Compressible (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ (encode : Sample X → Sample X) (decode : Sample X → X → Bool),
    ∀ S, Realizable H S →
      encode S ⊆ S ∧ (encode S).card ≤ k ∧ Fits (decode (encode S)) S

/-- Open conjecture. The same C works for every domain, class and bound d. -/
def LinearSampleCompression : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ),
    VCAtMost H d → Compressible H (C * d)

theorem agree_of_vc_zero {H : Set (X → Bool)} (hd : VCAtMost H 0)
    {f g : X → Bool} (hf : f ∈ H) (hg : g ∈ H) (x : X) : f x = g x := by
  by_contra hne
  have hs : Shatters H {x} := by
    intro b
    by_cases e : f x = b x
    · exact ⟨f, hf, by simpa using e⟩
    · have eg : g x = b x := by
        cases a : f x <;> cases c : g x <;> cases t : b x <;>
          simp_all
      exact ⟨g, hg, by simpa using eg⟩
  simpa using hd {x} hs

/-- Even an empty class is allowed. The decoder ignores the empty message. -/
theorem compress_zero {H : Set (X → Bool)} (hd : VCAtMost H 0) :
    Compressible H 0 := by
  by_cases hex : ∃ f, f ∈ H
  · obtain ⟨f, hf⟩ := hex
    refine ⟨fun _ => ∅, fun _ => f, ?_⟩
    rintro S ⟨g, hg, hfit⟩
    exact ⟨Finset.empty_subset S, le_rfl, fun x y hxy =>
      (agree_of_vc_zero hd hf hg x).trans (hfit x y hxy)⟩
  · refine ⟨fun _ => ∅, fun _ _ => false, ?_⟩
    rintro S ⟨g, hg, _⟩
    exact (hex ⟨g, hg⟩).elim

end ProjectSampleCompression

/-! SC06 subproblems: exact key-conflict formulation; finite incompatibility
certificate; a sample-adaptive majority-vote bound; and a conditional
seed-mass-to-two-part-message reduction. This is not a proof of the general
linear sample compression conjecture. The marked two-part result explicitly
allows side information; eliminating that is tracked separately. -/

namespace ProjectSampleCompression.Combinatorial

universe u
variable {X : Type u}

def Compatible (S T : Sample X) : Prop :=
  ∀ x b c, (x,b) ∈ S → (x,c) ∈ T → b = c

/-- The key itself is an allowed color. Incompatible samples may not share it. -/
def ConflictFree (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ enc : Sample X → Sample X,
    (∀ S, Realizable H S → enc S ⊆ S ∧ (enc S).card ≤ k) ∧
    (∀ S T, Realizable H S → Realizable H T → enc S = enc T → Compatible S T)

/-- Exact reduction to an unordered-subset list-coloring problem. -/
theorem compressible_iff_conflictFree {H : Set (X → Bool)} {k : ℕ} :
    Compressible H k ↔ ConflictFree H k := by
  classical
  constructor
  · rintro ⟨enc,dec,hok⟩
    refine ⟨enc,fun S hs => ⟨(hok S hs).1,(hok S hs).2.1⟩,?_⟩
    intro S T hs ht he x b c hb hc
    exact ((hok S hs).2.2 x b hb).symm.trans
      (he ▸ (hok T ht).2.2 x c hc)
  · rintro ⟨enc,hkeys,hcompat⟩
    let dec (K : Sample X) (x : X) : Bool :=
      decide (∃ S, Realizable H S ∧ enc S = K ∧ (x,true) ∈ S)
    refine ⟨enc,dec,fun S hs => ⟨(hkeys S hs).1,(hkeys S hs).2,?_⟩⟩
    intro x b hb
    cases b
    · have hn : ¬ ∃ T, Realizable H T ∧ enc T = enc S ∧ (x,true) ∈ T := by
        rintro ⟨T,ht,he,htrue⟩
        have hf : false = true := hcompat S T hs ht he.symm x false true hb htrue
        contradiction
      simp [dec,hn]
    · have hy : ∃ T, Realizable H T ∧ enc T = enc S ∧ (x,true) ∈ T :=
        ⟨S,hs,rfl,hb⟩
      simp [dec,hy]

noncomputable def allowedKeys (S : Sample X) (k : ℕ) : Finset (Sample X) :=
  by classical exact S.powerset.filter (fun T => T.card ≤ k)

noncomputable def keyCapacity (F : Finset (Sample X)) (k : ℕ) : ℕ :=
  by classical exact (F.biUnion (fun S => allowedKeys S k)).card

/-- On any pairwise incompatible family, keys must be distinct.
This gives an exact-cardinality necessary condition and finite obstruction. -/
theorem incompatible_family_key_bound {H : Set (X → Bool)} {k : ℕ}
    (hc : Compressible H k) (F : Finset (Sample X))
    (hr : ∀ S ∈ F, Realizable H S)
    (hcl : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → ¬ Compatible S T) :
    F.card ≤ keyCapacity F k := by
  classical
  obtain ⟨enc,hkeys,hcompat⟩ := compressible_iff_conflictFree.mp hc
  unfold keyCapacity
  apply Finset.card_le_card_of_injOn enc
  · intro S hS
    have hk := hkeys S (hr S hS)
    exact Finset.mem_biUnion.mpr ⟨S,hS,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hk.1,hk.2⟩⟩
  · intro S hS T hT he
    by_contra hne
    exact hcl S hS T hT hne (hcompat S T (hr S hS) (hr T hT) he)

/-- A witnessed capacity shortfall refutes the specific budget k. -/
theorem incompatible_family_obstructs {H : Set (X → Bool)} {k : ℕ}
    (F : Finset (Sample X)) (hr : ∀ S ∈ F, Realizable H S)
    (hcl : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → ¬ Compatible S T)
    (hsmall : keyCapacity F k < F.card) : ¬ Compressible H k :=
  fun hc => (not_lt_of_ge (incompatible_family_key_bound hc F hr hcl)) hsmall

noncomputable def versions (C : Finset (X → Bool)) (T : Sample X) : Finset (X → Bool) :=
  by classical exact C.filter (fun h => Fits h T)

noncomputable def votes (C : Finset (X → Bool)) (T : Sample X) (x : X) (b : Bool) :
    Finset (X → Bool) :=
  by classical exact (versions C T).filter (fun h => h x = b)

noncomputable def majority (C : Finset (X → Bool)) (T : Sample X) (x : X) : Bool :=
  decide ((votes C T x false).card ≤ (votes C T x true).card)

lemma versions_empty (C : Finset (X → Bool)) : versions C ∅ = C := by
  classical
  ext h
  simp [versions,Fits]

lemma versions_mono (C : Finset (X → Bool)) {T S : Sample X} (h : T ⊆ S) :
    versions C S ⊆ versions C T := by
  classical
  intro f hf
  obtain ⟨hfC,hfit⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨hfC,fun x b hb => hfit x b (h hb)⟩

lemma versions_insert (C : Finset (X → Bool)) (T : Sample X) (x : X) (b : Bool)
    [DecidableEq (X × Bool)] :
    versions C (insert (x,b) T) = votes C T x b := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨hc,hfit⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc,fun z a ha => ?_⟩,?_⟩
    · exact hfit z a (Finset.mem_insert_of_mem ha)
    · exact hfit x b (Finset.mem_insert_self _ _)
  · intro hf
    obtain ⟨hv,hb⟩ := Finset.mem_filter.mp hf
    obtain ⟨hc,hfit⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hc,fun z a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with he | ht
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hb
    · exact hfit z a ht

lemma votes_sum (C : Finset (X → Bool)) (T : Sample X) (x : X) :
    (votes C T x false).card + (votes C T x true).card = (versions C T).card := by
  classical
  have he : (versions C T).filter (fun f => ¬ f x = false) = votes C T x true := by
    ext f
    cases hx : f x <;> simp [votes,hx]
  have h := Finset.card_filter_add_card_filter_not (s := versions C T) (fun f => f x = false)
  rw [he] at h
  exact h

lemma mistake_halves (C : Finset (X → Bool)) (T : Sample X) (x : X) (b : Bool)
    [DecidableEq (X × Bool)] (he : majority C T x ≠ b) :
    2 * (versions C (insert (x,b) T)).card ≤ (versions C T).card := by
  classical
  rw [versions_insert]
  have hsum := votes_sum C T x
  cases b
  · simp [majority] at he
    omega
  · simp [majority] at he
    omega

/-- Descending along mistakes halves the version space, regardless of order. -/
lemma exists_good_extension (C : Finset (X → Bool)) (S : Sample X)
    (hpos : 0 < (versions C S).card) (n : ℕ)
    (T : Sample X) (hTS : T ⊆ S) (hn : (versions C T).card ≤ n) :
    ∃ U : Sample X, ∃ j : ℕ, U ⊆ S ∧ U.card ≤ T.card+j ∧
      Fits (majority C U) S ∧ 2^j * (versions C S).card ≤ (versions C T).card := by
  classical
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hfit : Fits (majority C T) S
    · exact ⟨T,0,hTS, by simp,hfit,by
        simpa using Finset.card_le_card (versions_mono C hTS)⟩
    · simp only [Fits,not_forall] at hfit
      obtain ⟨x,b,hb,hwrong⟩ := hfit
      let T' := insert (x,b) T
      have hT' : T' ⊆ S := Finset.insert_subset_iff.mpr ⟨hb,hTS⟩
      have hh : 2 * (versions C T').card ≤ (versions C T).card :=
        mistake_halves C T x b hwrong
      have hp : 0 < (versions C T').card :=
        hpos.trans_le (Finset.card_le_card (versions_mono C hT'))
      have hlt : (versions C T').card < n := by omega
      obtain ⟨U,j,hu,huc,huf,hum⟩ := ih _ hlt T' hT' le_rfl
      refine ⟨U,j+1,hu,?_,huf,?_⟩
      · have hcard : T'.card ≤ T.card+1 := Finset.card_insert_le (x,b) T
        omega
      · calc
          2^(j+1)*(versions C S).card = 2*(2^j*(versions C S).card) := by
            rw [Nat.pow_succ]; ac_rfl
          _ ≤ 2*(versions C T').card := Nat.mul_le_mul_left 2 hum
          _ ≤ (versions C T).card := hh

/-- Sample-wise compression bound; the decoder does not need the sample length,
the halving history, or any side-information bits. -/
theorem majority_key (C : Finset (X → Bool)) (S : Sample X)
    (hS : Realizable (↑C : Set (X → Bool)) S) :
    ∃ U : Sample X, U ⊆ S ∧ Fits (majority C U) S ∧
      2^U.card * (versions C S).card ≤ C.card := by
  classical
  obtain ⟨g,hg,hfit⟩ := hS
  have hp : 0 < (versions C S).card :=
    Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hfit⟩⟩
  obtain ⟨U,j,hu,hcard,huf,hmul⟩ :=
    exists_good_extension C S hp (versions C ∅).card ∅ (Finset.empty_subset _) le_rfl
  have hj : U.card ≤ j := by simpa using hcard
  refine ⟨U,hu,huf,?_⟩
  calc
    2^U.card * (versions C S).card ≤ 2^j * (versions C S).card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
    _ ≤ (versions C ∅).card := hmul
    _ = C.card := by rw [versions_empty]

/-- A class of at most 2^k hypotheses is compressible to k labeled examples. -/
theorem compressible_of_card_le_pow (C : Finset (X → Bool)) {k : ℕ}
    (hk : C.card ≤ 2^k) : Compressible (↑C : Set (X → Bool)) k := by
  classical
  have hkey : ∀ S, Realizable (↑C : Set (X → Bool)) S →
      ∃ U : Sample X, U ⊆ S ∧ U.card ≤ k ∧ Fits (majority C U) S := by
    intro S hS
    obtain ⟨U,hu,huf,hmul⟩ := majority_key C S hS
    obtain ⟨g,hg,hfit⟩ := hS
    have hp : 1 ≤ (versions C S).card :=
      Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hfit⟩⟩
    have hpow : 2^U.card ≤ 2^k := calc
      2^U.card = 2^U.card * 1 := by simp
      _ ≤ 2^U.card * (versions C S).card := Nat.mul_le_mul_left _ hp
      _ ≤ C.card := hmul
      _ ≤ 2^k := hk
    exact ⟨U,hu,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow,huf⟩
  refine ⟨fun S => if h : Realizable (↑C : Set (X → Bool)) S then
    Classical.choose (hkey S h) else ∅, majority C, ?_⟩
  intro S hs
  simpa only [dif_pos hs] using Classical.choose_spec (hkey S hs)

/-- A two-part message is NOT a side-information-free scheme. One can store
the union of the parts and their membership markers as auxiliary bits. -/
def TwoPartCompressible (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ (enc : Sample X → Sample X × Sample X)
    (dec : Sample X × Sample X → X → Bool),
    ∀ S, Realizable H S →
      (enc S).1 ⊆ S ∧ (enc S).2 ⊆ S ∧
      (enc S).1.card + (enc S).2.card ≤ k ∧ Fits (dec (enc S)) S

/-- A seed selects a fixed finite candidate pool for the decoder. The seed may
depend on the sample, but its pool may depend only on the seed. -/
def UniformSeedMass (H : Set (X → Bool)) (r t : ℕ) : Prop :=
  ∃ pool : Sample X → Finset (X → Bool),
    ∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧
        0 < (versions (pool K) S).card ∧
        (pool K).card ≤ 2^t * (versions (pool K) S).card

/-- A seed of length r that supplies enough consistent mass can be followed by
at most t majority-mistake points. Distinguishing the two parts is still
necessary; removing that auxiliary information is a separate theorem. -/
theorem two_part_of_seed_mass {H : Set (X → Bool)} {r t : ℕ}
    (h : UniformSeedMass H r t) : TwoPartCompressible H (r+t) := by
  classical
  obtain ⟨pool,hpool⟩ := h
  let dec (P : Sample X × Sample X) := majority (pool P.1) P.2
  have pick : ∀ S, Realizable H S → ∃ P : Sample X × Sample X,
      P.1 ⊆ S ∧ P.2 ⊆ S ∧ P.1.card+P.2.card ≤ r+t ∧ Fits (dec P) S := by
    intro S hS
    obtain ⟨K,hK,hr,hpos,hmass⟩ := hpool S hS
    obtain ⟨g,hg⟩ := Finset.card_pos.mp hpos
    obtain ⟨hgc,hgf⟩ := Finset.mem_filter.mp hg
    have hreal : Realizable (↑(pool K) : Set (X → Bool)) S := ⟨g,hgc,hgf⟩
    obtain ⟨U,hU,hfit,hmul⟩ := majority_key (pool K) S hreal
    have ht : U.card ≤ t := by
      by_contra hnot
      have hlt : t < U.card := by omega
      have hp : 2^t < 2^U.card := Nat.pow_lt_pow_right (by decide) hlt
      have hlt' := Nat.mul_lt_mul_of_pos_right hp hpos
      exact (not_lt_of_ge (hmul.trans hmass)) hlt'
    exact ⟨(K,U),hK,hU, Nat.add_le_add hr ht,hfit⟩
  refine ⟨fun S => if h : Realizable H S then Classical.choose (pick S h)
    else (∅,∅), dec, ?_⟩
  intro S hs
  simpa only [dif_pos hs] using Classical.choose_spec (pick S hs)

#print axioms two_part_of_seed_mass
#print axioms compressible_iff_conflictFree
#print axioms incompatible_family_key_bound
#print axioms incompatible_family_obstructs
#print axioms majority_key
#print axioms compressible_of_card_le_pow
end ProjectSampleCompression.Combinatorial

/-! SC04–05 interface. External results intentionally appear as propositions, not axioms.
The fixed side alphabet is Fin (2^b). The explicit powerset-pair ranking proves
that two marked subsets cost at most 2k bits. BitElimination is the positive-
budget version of Zhou–Rong–Lin 2026 Proposition 11; QuadraticWithBits is
Li 2026's cited total-budget bound for positive VC dimension. Their sources
have not been imported in this file; quadratic_bridge and seed_bridge are
conditional on the precise stated inputs. -/

namespace ProjectSampleCompression.SideInformation

open ProjectSampleCompression
universe u
variable {X : Type u}

/-- Fixed finite auxiliary alphabet of at most b bits. -/
def SideCompressible (H : Set (X → Bool)) (k b : ℕ) : Prop :=
  ∃ (enc : Sample X → Sample X × Fin (2^b))
    (dec : Sample X × Fin (2^b) → X → Bool),
    ∀ S, Realizable H S → (enc S).1 ⊆ S ∧ (enc S).1.card ≤ k ∧ Fits (dec (enc S)) S

noncomputable def pairRank (U : Sample X) (k : ℕ) (hU : U.card ≤ k) :
    (↥U.powerset × ↥U.powerset) ↪ Fin (2^(2*k)) := by
  classical
  have he : Fintype.card (↥U.powerset × ↥U.powerset) ≤ 2^(2*k) := by
    rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset, ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb he)

local instance powersetPairNonempty (U : Sample X) :
    Nonempty (↥U.powerset × ↥U.powerset) :=
  ⟨(⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩,
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩)⟩

theorem twoPart_side {H : Set (X → Bool)} {k : ℕ}
    (h : Combinatorial.TwoPartCompressible H k) : SideCompressible H k (2*k) := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  let make (S : Sample X) : Sample X × Fin (2^(2*k)) :=
    let P := enc S
    let U := P.1 ∪ P.2
    if hU : U.card ≤ k then
      (U,pairRank U k hU
        (⟨P.1,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
         ⟨P.2,Finset.mem_powerset.mpr Finset.subset_union_right⟩))
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  let read (Z : Sample X × Fin (2^(2*k))) : X → Bool :=
    if hU : Z.1.card ≤ k then
      let P := Function.invFun (pairRank Z.1 k hU) Z.2
      dec (P.1.val,P.2.val)
    else fun _ => false
  refine ⟨make,read,?_⟩
  intro S hS
  obtain ⟨h1,h2,hk,hfit⟩ := hok S hS
  let P := enc S
  let U := P.1 ∪ P.2
  have hU : U.card ≤ k := (Finset.card_union_le _ _).trans hk
  let p : ↥U.powerset × ↥U.powerset :=
    (⟨P.1,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
     ⟨P.2,Finset.mem_powerset.mpr Finset.subset_union_right⟩)
  have hm : make S = (U,pairRank U k hU p) := by simp [make,P,U,p,hU]
  have hread : read (make S) = dec (enc S) := by
    rw [hm]
    dsimp only [read]
    rw [dif_pos hU]
    rw [Function.leftInverse_invFun (pairRank U k hU).injective p]
  rw [hm]
  refine ⟨Finset.union_subset h1 h2,hU,?_⟩
  rw [← hm,hread]
  exact hfit

/-- An empty auxiliary alphabet budget carries no information. -/
theorem zeroBits {H : Set (X → Bool)} {k : ℕ}
    (h : SideCompressible H k 0) : Compressible H k := by
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun S => (enc S).1, fun U => dec (U,⟨0,by decide⟩),?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨hsub,hcard,?_⟩
  have he : (enc S).2 = (⟨0,by decide⟩ : Fin (2^0)) := by
    apply Fin.ext
    have hh := (enc S).2.isLt
    norm_num at hh
    omega
  have hp : ((enc S).1, (⟨0,by decide⟩ : Fin (2^0))) = enc S := by
    rw [← he]
  simpa only [hp] using hfit

def BitElimination : Prop :=
  ∀ (X : Type u) (H : Set (X → Bool)) (k b : ℕ),
    0 < k+b → SideCompressible H k b → Compressible H (9*k+3*b+3)

def QuadraticWithBits : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ), 0 < d → VCAtMost H d →
    ∃ k b : ℕ, k+b ≤ C*d*d ∧ SideCompressible H k b

def QuadraticNoBits : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ), VCAtMost H d →
    Compressible H (C*d*d)

theorem compressible_mono {H : Set (X → Bool)} {k l : ℕ}
    (h : Compressible H k) (hkl : k ≤ l) : Compressible H l := by
  obtain ⟨e,r,hh⟩ := h
  exact ⟨e,r,fun S hs => ⟨(hh S hs).1,(hh S hs).2.1.trans hkl,(hh S hs).2.2⟩⟩

theorem eliminate_all (hbits : BitElimination.{u}) {H : Set (X → Bool)} {k b : ℕ}
    (h : SideCompressible H k b) : Compressible H (9*k+3*b+3) := by
  by_cases hp : 0 < k+b
  · exact hbits X H k b hp h
  · have hb : b = 0 := by omega
    subst b
    exact compressible_mono (zeroBits h) (by omega)

theorem quadratic_bridge (hli : QuadraticWithBits.{u}) (hbits : BitElimination.{u}) :
    QuadraticNoBits.{u} := by
  obtain ⟨C,hC⟩ := hli
  refine ⟨9*C+3,?_⟩
  intro X H d hd
  by_cases h0 : d=0
  · subst d
    simpa using compress_zero hd
  obtain ⟨k,b,hkb,hs⟩ := hC X H d (Nat.pos_of_ne_zero h0) hd
  apply compressible_mono (eliminate_all hbits hs)
  have ht : 9*k+3*b+3 ≤ 9*(C*d*d)+3 := by omega
  have hdd : 1 ≤ d*d := Nat.mul_pos (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h0)
  calc
    9*k+3*b+3 ≤ 9*(C*d*d)+3 := ht
    _ ≤ 9*(C*d*d)+3*(d*d) := by omega
    _ = (9*C+3)*d*d := by ring

theorem seed_bridge {H : Set (X → Bool)} {r t : ℕ} (hbits : BitElimination.{u})
    (h : Combinatorial.UniformSeedMass H r t) :
    Compressible H (15*(r+t)+3) := by
  have hs := twoPart_side (Combinatorial.two_part_of_seed_mass h)
  have ht := eliminate_all hbits hs
  exact compressible_mono ht (by omega)

#print axioms twoPart_side
#print axioms zeroBits
#print axioms quadratic_bridge
#print axioms seed_bridge
end ProjectSampleCompression.SideInformation

/-! SC03: compactness (finite character) for labeled sample compression
without side information. The decoder space is the compact product of copies
of the discrete Boolean space. Each realizable finite sample defines a closed
constraint, and finite restrictions give the finite intersection property.
The original conjecture is not assumed or proved here. -/

namespace ProjectSampleCompression.Compactness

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
    simp only [Good,Set.mem_setOf_eq,Set.mem_iUnion,keys,Finset.mem_filter,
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
    simp only [D,dif_pos hx,pull_map]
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
  simpa only [dif_pos hs] using Classical.choose_spec (hchoose S hs)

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
end ProjectSampleCompression.Compactness

/-! Transport bridge for the published Lean companion, which uses universe
Type. A proof on finite ordinal domains Fin n suffices to eliminate side
information in the original arbitrary-universe model by compactness. -/

namespace ProjectSampleCompression.FiniteTransport

universe u v
variable {X : Type u} {Y : Type v}
open ProjectSampleCompression.Compactness
open ProjectSampleCompression.SideInformation

def PullClass (e : X ≃ Y) (H : Set (X → Bool)) : Set (Y → Bool) :=
  {g | (fun x => g (e x)) ∈ H}

def mapE (e : X ≃ Y) (S : Sample X) : Sample Y :=
  S.map (e.toEmbedding.prodMap (Function.Embedding.refl Bool))

@[simp] lemma mem_mapE (e : X ≃ Y) (S : Sample X) (y : Y) (b : Bool) :
    (y,b) ∈ mapE e S ↔ (e.symm y,b) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨x,c⟩,hp,he⟩ := Finset.mem_map.mp h
    have hx : e x = y := congrArg Prod.fst he
    have hc : c = b := congrArg Prod.snd he
    subst c
    rw [← hx,Equiv.symm_apply_apply]
    exact hp
  · intro h
    refine Finset.mem_map.mpr ⟨(e.symm y,b),h,?_⟩
    change (e (e.symm y),b) = (y,b)
    simp

@[simp] lemma mapE_symm_mapE (e : X ≃ Y) (S : Sample X) :
    mapE e.symm (mapE e S) = S := by
  ext p
  rcases p with ⟨x,b⟩
  simp

lemma mapE_mono (e : X ≃ Y) {S T : Sample X} (h : S ⊆ T) :
    mapE e S ⊆ mapE e T :=
  Finset.map_subset_map.mpr h

@[simp] lemma card_mapE (e : X ≃ Y) (S : Sample X) : (mapE e S).card = S.card :=
  Finset.card_map _

@[simp] lemma pullClass_symm (e : X ≃ Y) (H : Set (X → Bool)) :
    PullClass e.symm (PullClass e H) = H := by
  ext g
  change (fun x => g (e.symm (e x))) ∈ H ↔ g ∈ H
  simp

lemma vc_equiv (e : X ≃ Y) {H : Set (X → Bool)} {d : ℕ}
    (hd : VCAtMost H d) : VCAtMost (PullClass e H) d := by
  classical
  intro B hB
  let A := B.map e.symm.toEmbedding
  have hA : Shatters H A := by
    intro b
    obtain ⟨f,hf,hfit⟩ := hB (fun y => b (e.symm y))
    refine ⟨fun x => f (e x),hf,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change f (e (e.symm y)) = b (e.symm y)
    simpa only [Equiv.apply_symm_apply] using hfit y hy
  simpa only [A,Finset.card_map] using hd A hA

lemma realizable_pull_equiv (e : X ≃ Y) {H : Set (X → Bool)} {S : Sample Y}
    (hS : Realizable (PullClass e H) S) : Realizable H (mapE e.symm S) := by
  obtain ⟨g,hg,hfit⟩ := hS
  refine ⟨fun x => g (e x),hg,?_⟩
  intro x b hb
  exact hfit (e x) b (mem_mapE e.symm S x b |>.mp hb)

theorem side_equiv (e : X ≃ Y) {H : Set (X → Bool)} {k b : ℕ}
    (h : SideCompressible H k b) : SideCompressible (PullClass e H) k b := by
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun S => (mapE e (enc (mapE e.symm S)).1,(enc (mapE e.symm S)).2),
    fun U y => dec (mapE e.symm U.1,U.2) (e.symm y),?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok (mapE e.symm S) (realizable_pull_equiv e hs)
  refine ⟨?_,by simpa only [card_mapE] using hcard,?_⟩
  · have hm := mapE_mono e hsub
    have he : mapE e (mapE e.symm S) = S := mapE_symm_mapE e.symm S
    rw [he] at hm
    exact hm
  · intro y c hy
    change dec (mapE e.symm (mapE e (enc (mapE e.symm S)).1),
      (enc (mapE e.symm S)).2) (e.symm y) = c
    rw [mapE_symm_mapE]
    apply hfit (e.symm y) c
    apply (mem_mapE e.symm S (e.symm y) c).mpr
    change (e (e.symm y),c) ∈ S
    simpa only [Equiv.apply_symm_apply] using hy

theorem compressible_equiv (e : X ≃ Y) {H : Set (X → Bool)} {k : ℕ}
    (h : Compressible H k) : Compressible (PullClass e H) k := by
  apply zeroBits
  apply side_equiv e
  obtain ⟨enc,dec,hok⟩ := h
  exact ⟨fun S => (enc S,⟨0,by decide⟩),fun U => dec U.1,hok⟩

theorem side_restrict {H : Set (X → Bool)} {k b : ℕ}
    (hc : SideCompressible H k b) (A : Finset X) :
    SideCompressible (Restrict H A) k b := by
  classical
  obtain ⟨enc,dec,hok⟩ := hc
  refine ⟨fun S => (pull A (enc (S.map (sampleEmbed A))).1,(enc (S.map (sampleEmbed A))).2),
    fun U x => dec (U.1.map (sampleEmbed A),U.2) x,?_⟩
  intro S hS
  obtain ⟨hsub,hcard,hfit⟩ := hok _ (realizable_map hS)
  have hs : ∀ p ∈ (enc (S.map (sampleEmbed A))).1, p.1 ∈ A := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp (hsub hp)
    exact q.1.property
  have hmap := map_pull A (enc (S.map (sampleEmbed A))).1 hs
  refine ⟨?_,?_,?_⟩
  · apply (Finset.map_subset_map (f := sampleEmbed A)).mp
    rw [hmap]
    exact hsub
  · change (pull A (enc (S.map (sampleEmbed A))).1).card ≤ k
    rw [← Finset.card_map (sampleEmbed A),hmap]
    exact hcard
  · intro x y hxy
    change dec ((pull A (enc (S.map (sampleEmbed A))).1).map (sampleEmbed A),
      (enc (S.map (sampleEmbed A))).2) x = y
    rw [hmap]
    have hmem : sampleEmbed A (x,y) ∈ S.map (sampleEmbed A) :=
      Finset.mem_map.mpr ⟨(x,y),hxy,rfl⟩
    exact hfit x y hmem

/-- Enough to prove the published theorem in universe 0 on finite ordinal domains. -/
def FinBitElimination : Prop :=
  ∀ n : ℕ, ∀ (H : Set (Fin n → Bool)) (k b : ℕ),
    0 < k+b → SideCompressible H k b → Compressible H (9*k+3*b+3)

theorem bitElimination_of_fin (h : FinBitElimination) : BitElimination.{u} := by
  classical
  intro X H k b hpos hc
  apply compressible_of_finite_restrictions
  intro A
  let e := Fintype.equivFin A
  have hs := side_equiv e (side_restrict hc A)
  have hfin := h _ _ _ _ hpos hs
  have ht := compressible_equiv e.symm hfin
  simpa only [pullClass_symm] using ht

/-- The analogous finite-domain transfer for the side-free quadratic theorem. -/
def FinQuadraticNoBits : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∀ (H : Set (Fin n → Bool)) (d : ℕ),
    VCAtMost H d → Compressible H (C*d*d)

theorem quadraticNoBits_of_fin (h : FinQuadraticNoBits) : QuadraticNoBits.{u} := by
  classical
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro X H d hd
  apply compressible_of_finite_restrictions
  intro A
  let e := Fintype.equivFin A
  have hvc := vc_equiv e (vcAtMost_restrict hd A)
  have hfin := hC _ _ _ hvc
  have ht := compressible_equiv e.symm hfin
  simpa only [pullClass_symm] using ht

#print axioms side_restrict
#print axioms side_equiv
#print axioms bitElimination_of_fin
#print axioms quadraticNoBits_of_fin
end ProjectSampleCompression.FiniteTransport

/-! Adapter for Zhou--Rong--Lin, arXiv:2612.25653v1, Proposition 11.
The upstream code is unchanged; this file only connects it to the local model. -/
namespace ProjectSampleCompression.FiniteTransport

open ProjectSampleCompression.SideInformation
universe u

theorem fin_bit_elimination : FinBitElimination := by
  classical
  intro n H k b hpos hs
  obtain ⟨e,d,he⟩ := hs
  let Q : Sample (Fin n) → Prop := Realizable H
  let firstDecoder (s : Sample (Fin n)) (x : Fin n) : Bool := decide ((x,true) ∈ s)
  let D (t : Sample (Fin n)) (j : Fin (2^b)) : Fin n → Bool := d (t,j)
  have first : ∀ s, Q s → ∃ a : Sample (Fin n),
      a ⊆ s ∧ a.card = s.card ∧ (a = s ∨ a.card % 4 = 3) ∧
        TwoKeys.Correct (firstDecoder a) s := by
    intro s hr
    refine ⟨s,Finset.Subset.rfl,rfl,Or.inl rfl,?_⟩
    obtain ⟨f,_,hf⟩ := hr
    rintro ⟨x,y⟩ hp
    cases y
    · simp only [firstDecoder,decide_eq_false_iff_not]
      intro ht
      have hc := (hf x false hp).symm.trans (hf x true ht)
      contradiction
    · simp [firstDecoder,hp]
  have second : ∀ s, Q s → ∃ t : Sample (Fin n), t ⊆ s ∧ t.card ≤ k ∧
      ∃ j : Fin (2^b), TwoKeys.Correct (D t j) s := by
    intro s hr
    obtain ⟨hsub,hcard,hfit⟩ := he s hr
    refine ⟨(e s).1,hsub,hcard,(e s).2,?_⟩
    rintro ⟨x,y⟩ hp
    simpa [D] using hfit x y hp
  obtain ⟨hnum,E,R,hER⟩ :=
    TwoKeys.unordered (X := Fin n) (A := Fin (2^b)) (k := k) (b := b)
      (by simp) hpos Q (fun s => s.card) firstDecoder D first second
  refine ⟨E,R,?_⟩
  intro s hs
  obtain ⟨hsub,hcard,hfit⟩ := hER s hs
  refine ⟨hsub,hcard.trans ((min_le_right _ _).trans ((min_le_right _ _).trans hnum)),?_⟩
  intro x y hp
  exact hfit (x,y) hp

theorem bit_elimination : BitElimination.{u} :=
  bitElimination_of_fin fin_bit_elimination

#print axioms fin_bit_elimination
#print axioms bit_elimination
end ProjectSampleCompression.FiniteTransport

/-! Local adapter for Li (2026), Entropy-estimates-v1.0.0, preserving
its fixed b-bit alphabet and cost. The upstream namespace is isolated
as SampleCompression during replay to avoid local identifier collisions. -/
namespace ProjectSampleCompression.FiniteTransport
open ProjectSampleCompression.SideInformation
universe u

def LiQuadraticStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ),
    H.Nonempty → 1 ≤ d →
    (∀ S, SampleCompression.Compactness.Shattered H S → S.card ≤ d) →
    ∃ k b : ℕ, k+b ≤ C*d^2 ∧ SampleCompression.Compactness.Compressible H k b

theorem side_of_li {X : Type} {H : Set (X → Bool)} {k b : ℕ}
    (h : SampleCompression.Compactness.Compressible H k b) :
    SideCompressible H k b := by
  classical
  let rank : (Fin b → Bool) ≃ Fin (2^b) :=
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_pi_const]; simp))
  obtain ⟨e,d,ho⟩ := h
  let enc (S : Sample X) : Sample X × Fin (2^b) := ((e S).1,rank (e S).2)
  let dec (m : Sample X × Fin (2^b)) : X → Bool := d (m.1,rank.symm m.2)
  refine ⟨enc,dec,?_⟩
  rintro S ⟨f,hf,hfit⟩
  have hr : SampleCompression.Compactness.Realizable H S :=
    ⟨f,hf,fun z hz => hfit z.1 z.2 hz⟩
  obtain ⟨hsub,hcard,hd⟩ := ho S hr
  refine ⟨hsub,hcard,?_⟩
  intro x y hxy
  simpa [enc,dec] using hd (x,y) hxy

theorem quadratic_with_bits_of_li (hli : LiQuadraticStatement) :
    QuadraticWithBits.{0} := by
  obtain ⟨C,hC,hli⟩ := hli
  refine ⟨C,?_⟩
  intro X H d hd hv
  by_cases he : H.Nonempty
  · obtain ⟨k,b,hkb,hscheme⟩ := hli X H d he hd (fun S hS => hv S hS)
    exact ⟨k,b,by simpa [pow_two,Nat.mul_assoc] using hkb,side_of_li hscheme⟩
  · refine ⟨0,0,by simp,fun _ => (∅,⟨0,by decide⟩),fun _ _ => false,?_⟩
    rintro S ⟨f,hf,_⟩
    exact (he ⟨f,hf⟩).elim

theorem quadratic_no_bits_of_li (hli : LiQuadraticStatement) :
    QuadraticNoBits.{u} := by
  obtain ⟨C,hC⟩ := quadratic_bridge (quadratic_with_bits_of_li hli) bit_elimination
  exact quadraticNoBits_of_fin ⟨C,fun n => hC (Fin n)⟩

#print axioms side_of_li
#print axioms quadratic_with_bits_of_li
#print axioms quadratic_no_bits_of_li

end ProjectSampleCompression.FiniteTransport

namespace ProjectSampleCompression.FiniteTransport
open ProjectSampleCompression.SideInformation
universe u

/-- This is the unconditional Li adapter, checked against the real AtMost module. -/
theorem li_quadratic_with_bits : QuadraticWithBits.{0} :=
  quadratic_with_bits_of_li SampleCompression.quadraticAtMost

/-- Arbitrary-universe side-free quadratic target for the local model. -/
theorem li_quadratic_no_bits : QuadraticNoBits.{u} :=
  quadratic_no_bits_of_li SampleCompression.quadraticAtMost

#print axioms li_quadratic_with_bits
#print axioms li_quadratic_no_bits
end ProjectSampleCompression.FiniteTransport

