import SampleCompression
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Powerset

/-! SC06 subproblems: exact key-conflict formulation; finite incompatibility
certificate; a sample-adaptive majority-vote bound; and a conditional
seed-mass-to-two-part-message reduction. This is not a proof of the general
linear sample compression conjecture. The marked two-part result explicitly
allows side information; eliminating that is tracked separately. -/

namespace SampleCompression.Combinatorial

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
  | ind n ih =>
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
  simpa only [dite_eq_left hs] using Classical.choose_spec (hkey S hs)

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
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

#print axioms two_part_of_seed_mass
#print axioms compressible_iff_conflictFree
#print axioms incompatible_family_key_bound
#print axioms incompatible_family_obstructs
#print axioms majority_key
#print axioms compressible_of_card_le_pow
end SampleCompression.Combinatorial
