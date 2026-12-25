import SampleCompressionSmallPool

/-! A genuine finite obstruction to the selectable one-point weak-trace
target: six hypotheses on four coordinates, VC dimension at most two.
The finite SAT refutation is replayed by a small generic Lean checker
whose soundness is proved below; the certificate is checked by kernel
reduction (`decide`), not an untrusted solver result. -/
namespace SampleCompression.SeedResearch.SmallObstruction

def rowBits (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 3 | 1 => 4 | 2 => 9 | 3 => 10 | 4 => 12 | _ => 15

def hardRow (i : Fin 6) (x : Fin 4) : Bool := (rowBits i).testBit x.val
def hardClass : Set (Fin 4 → Bool) := Set.range hardRow

def hardSample (m y : Nat) : Sample (Fin 4) :=
  Finset.univ.filter fun p => m.testBit p.1.val = true ∧ p.2 = y.testBit p.1.val

def hardFitCode (i : Fin 6) (m y : Nat) : Bool :=
  (List.finRange 4).all fun x => (!m.testBit x.val) || (hardRow i x == y.testBit x.val)

lemma hardFit_iff (i : Fin 6) (m y : Nat) :
    Fits (hardRow i) (hardSample m y) ↔ hardFitCode i m y = true := by
  classical
  unfold hardFitCode
  constructor
  · intro hf
    apply List.all_eq_true.mpr
    intro x hx
    cases hm : m.testBit x.val
    · simp
    · have hmem : (x,y.testBit x.val) ∈ hardSample m y := by simp [hardSample,hm]
      have hh := hf x _ hmem
      simp [hh]
  · intro hb x b hp
    obtain ⟨_,hm,hy⟩ := Finset.mem_filter.mp hp
    have h := List.all_eq_true.mp hb x (by simp)
    simp [hm] at h
    exact h.trans hy.symm

def hardKeys : List (Option (Fin 4 × Bool)) :=
  none :: (List.finRange 4).flatMap (fun x => [some (x,false),some (x,true)])

def keySample : Option (Fin 4 × Bool) → Sample (Fin 4)
  | none => ∅
  | some p => {p}

def keyAllowed (k : Option (Fin 4 × Bool)) (m y : Nat) : Bool :=
  match k with
  | none => true
  | some p => m.testBit p.1.val && (p.2 == y.testBit p.1.val)

def rowTrace (k : Option (Fin 4 × Bool)) (i : Fin 6) : Bool :=
  match k with
  | none => false
  | some p => hardRow i p.1

structure SmallAtom where
  key : Option (Fin 4 × Bool)
  trace : Bool
  row : Fin 6
  deriving DecidableEq, Repr

def hardClause (m y : Nat) : List SmallAtom :=
  (hardKeys.filter fun k => keyAllowed k m y).flatMap fun k =>
    ((List.finRange 6).filter fun i => hardFitCode i m y).map
      fun i => ⟨k,rowTrace k i,i⟩

def hardHolds (pool : Sample (Fin 4) → Finset (Fin 4 → Bool)) (a : SmallAtom) : Prop :=
  rowTrace a.key a.row = a.trace ∧ hardRow a.row ∈ pool (keySample a.key)

lemma hardRow_inj : Function.Injective hardRow := by
  decide

lemma same_cell_unique (pool : Sample (Fin 4) → Finset (Fin 4 → Bool))
    (hpool : IsTraceSystem hardClass pool) {a b : SmallAtom}
    (ha : hardHolds pool a) (hb : hardHolds pool b)
    (hk : a.key = b.key) (ht : a.trace = b.trace) : a.row = b.row := by
  classical
  have htrace : rowTrace a.key a.row = rowTrace a.key b.row := by
    rw [ha.1,ht,hk,hb.1]
  have he : correctPoints (hardRow a.row) (keySample a.key) =
      correctPoints (hardRow b.row) (keySample a.key) := by
    apply trace_agree_of_point_agree
    intro p hp
    cases hh : a.key with
    | none => simp [hh,keySample] at hp
    | some q =>
      have hpq : p=q := by simpa [hh,keySample] using hp
      subst p
      simpa [hh,rowTrace] using htrace
  exact hardRow_inj ((hpool (keySample a.key)).2.2 ha.2 (hk ▸ hb.2) he)

lemma hardKeys_complete (k : Option (Fin 4 × Bool)) : k ∈ hardKeys := by
  cases k with
  | none => simp [hardKeys]
  | some p =>
    obtain ⟨x,b⟩ := p
    cases b <;> simp [hardKeys,List.mem_flatMap]

lemma small_key_of_subset {K : Sample (Fin 4)} {m y : Nat}
    (hK : K ⊆ hardSample m y) (hk : K.card ≤ 1) :
    ∃ k, keySample k = K ∧ keyAllowed k m y = true := by
  classical
  by_cases h0 : K.Nonempty
  · obtain ⟨p,hp⟩ := h0
    have he : K = {p} := by
      ext q
      constructor
      · intro hq
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hk q hq p hp)
      · intro hq
        exact (Finset.mem_singleton.mp hq).symm ▸ hp
    obtain ⟨_,hm,hy⟩ := Finset.mem_filter.mp (hK hp)
    exact ⟨some p,he.symm,by simp [keyAllowed,hm,hy]⟩
  · exact ⟨none,(Finset.not_nonempty_iff_eq_empty.mp h0).symm,rfl⟩

lemma hardClause_sound (pool : Sample (Fin 4) → Finset (Fin 4 → Bool))
    (hpool : IsTraceSystem hardClass pool)
    (hcover : ∀ S, Realizable hardClass S → ∃ K : Sample (Fin 4),
      K ⊆ S ∧ K.card ≤ 1 ∧ WeakLaw (pool K) S)
    (m y : Nat) (hreal : (List.finRange 6).any (fun i => hardFitCode i m y) = true) :
    ∃ a ∈ hardClause m y, hardHolds pool a := by
  classical
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hreal
  have hS : Realizable hardClass (hardSample m y) :=
    ⟨hardRow i,⟨i,rfl⟩,(hardFit_iff i m y).mpr hi⟩
  obtain ⟨K,hK,hKc,hlaw⟩ := hcover _ hS
  obtain ⟨g,hg,hfit⟩ := (singleton_key_weak_iff hpool hKc).mp hlaw
  obtain ⟨j,rfl⟩ := (hpool K).1 hg
  obtain ⟨k,hk,hka⟩ := small_key_of_subset hK hKc
  let a : SmallAtom := ⟨k,rowTrace k j,j⟩
  have hcode := (hardFit_iff j m y).mp hfit
  refine ⟨a,?_,⟨rfl,?_⟩⟩
  · unfold hardClause
    apply List.mem_flatMap.mpr
    refine ⟨k,List.mem_filter.mpr ⟨hardKeys_complete k,hka⟩,?_⟩
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨by simp,hcode⟩,rfl⟩
  · rw [hk]
    exact hg

/-- A branch is viable iff every assigned atom in the path either belongs
to a different trace cell or selects exactly the same row. -/
def atomViable (path : List SmallAtom) (a : SmallAtom) : Bool :=
  path.all fun b => decide (a.key ≠ b.key ∨ a.trace ≠ b.trace ∨ a.row = b.row)

inductive ProofTree where
  | node (m y : Nat) (children : List (SmallAtom × ProofTree))

def verifyTree : Nat → List SmallAtom → ProofTree → Bool
  | 0, _, _ => false
  | n+1, path, .node m y children =>
    ((List.finRange 6).any (fun i => hardFitCode i m y)) &&
    decide ((children.map Prod.fst).toFinset =
      ((hardClause m y).filter (atomViable path)).toFinset) &&
    children.all (fun a => verifyTree n (a.1::path) a.2)

lemma atomViable_of_holds {pool : Sample (Fin 4) → Finset (Fin 4 → Bool)}
    (hpool : IsTraceSystem hardClass pool) {path : List SmallAtom}
    (hpath : ∀ b ∈ path, hardHolds pool b) {a : SmallAtom}
    (ha : hardHolds pool a) : atomViable path a = true := by
  apply List.all_eq_true.mpr
  intro b hb
  apply decide_eq_true
  by_cases hk : a.key = b.key
  · by_cases ht : a.trace = b.trace
    · exact Or.inr (Or.inr (same_cell_unique pool hpool ha (hpath b hb) hk ht))
    · exact Or.inr (Or.inl ht)
  · exact Or.inl hk

/-- Generic soundness: a certificate branches on every still-viable
representative for a realizable sample. An empty branch is a contradiction. -/
theorem verifyTree_sound (pool : Sample (Fin 4) → Finset (Fin 4 → Bool))
    (hpool : IsTraceSystem hardClass pool)
    (hcover : ∀ S, Realizable hardClass S → ∃ K : Sample (Fin 4),
      K ⊆ S ∧ K.card ≤ 1 ∧ WeakLaw (pool K) S) :
    ∀ n path t, (∀ a ∈ path, hardHolds pool a) → verifyTree n path t = true → False := by
  classical
  intro n
  induction n with
  | zero => intros; simp [verifyTree] at *
  | succ n ih =>
    intro path t hpath hcheck
    cases t with
    | node m y ch =>
      simp only [verifyTree,Bool.and_eq_true,decide_eq_true_eq] at hcheck
      obtain ⟨⟨hreal,hbranches⟩,hcheck⟩ := hcheck
      obtain ⟨a,ha,hholds⟩ := hardClause_sound pool hpool hcover m y hreal
      have hv := atomViable_of_holds hpool hpath hholds
      have ham : a ∈ ((hardClause m y).filter (atomViable path)).toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha,hv⟩)
      rw [← hbranches] at ham
      obtain ⟨b,hb,he⟩ := List.mem_map.mp (List.mem_toFinset.mp ham)
      have hbcheck := List.all_eq_true.mp hcheck b hb
      apply ih (b.1::path) b.2
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact he.symm ▸ hholds
        · exact hpath z hz
      · exact hbcheck

def hardTree : ProofTree :=
  .node 3 1 [((SmallAtom.mk none false 2), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 9 0 [((SmallAtom.mk (some (3, false)) false 1), .node 9 1 [((SmallAtom.mk (some (0, true)) true 0), .node 5 5 [((SmallAtom.mk (some (2, true)) true 5), .node 5 4 [])])])]), ((SmallAtom.mk (some (1, true)) true 3), .node 6 6 [((SmallAtom.mk (some (2, true)) true 5), .node 10 2 [((SmallAtom.mk (some (3, false)) false 0), .node 12 4 [])])])]), ((SmallAtom.mk (some (0, true)) true 2), .node 5 5 [((SmallAtom.mk none false 5), .node 9 1 [((SmallAtom.mk (some (3, false)) false 0), .node 9 0 [((SmallAtom.mk (some (0, false)) false 1), .node 3 2 [((SmallAtom.mk (some (1, true)) true 3), .node 5 0 [((SmallAtom.mk (some (2, false)) false 3), .node 7 3 [])])])])]), ((SmallAtom.mk (some (2, true)) true 5), .node 9 1 [((SmallAtom.mk none false 0), .node 12 4 [((SmallAtom.mk (some (3, false)) false 1), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 5 4 []), ((SmallAtom.mk (some (1, true)) true 3), .node 11 11 [((SmallAtom.mk (some (3, true)) true 5), .node 13 12 [((SmallAtom.mk (some (0, false)) false 4), .node 5 0 [((SmallAtom.mk (some (2, false)) false 3), .node 6 0 [((SmallAtom.mk (some (1, false)) false 2), .node 6 4 [])])])])])])]), ((SmallAtom.mk (some (3, false)) false 0), .node 12 4 [((SmallAtom.mk none false 1), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 13 12 [((SmallAtom.mk (some (3, true)) true 4), .node 11 11 [((SmallAtom.mk (some (1, true)) true 5), .node 7 3 [((SmallAtom.mk (some (2, false)) false 0), .node 12 8 [])])])]), ((SmallAtom.mk (some (1, true)) true 3), .node 3 3 [])])])])]), ((SmallAtom.mk (some (1, false)) false 2), .node 10 0 [((SmallAtom.mk none false 1), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 11 8 [((SmallAtom.mk (some (3, true)) true 4), .node 5 5 [((SmallAtom.mk (some (0, true)) true 5), .node 9 1 [((SmallAtom.mk (some (3, false)) false 0), .node 13 9 [((SmallAtom.mk (some (2, false)) false 2), .node 7 3 [((SmallAtom.mk (some (1, true)) true 0), .node 10 10 [])])])]), ((SmallAtom.mk (some (2, true)) true 5), .node 9 1 [((SmallAtom.mk (some (0, true)) true 0), .node 9 9 []), ((SmallAtom.mk (some (3, false)) false 0), .node 9 9 [((SmallAtom.mk (some (0, true)) true 2), .node 11 11 [((SmallAtom.mk (some (1, true)) true 5), .node 7 3 [((SmallAtom.mk (some (2, false)) false 0), .node 12 8 [])])]), ((SmallAtom.mk (some (0, true)) true 5), .node 13 9 [((SmallAtom.mk (some (2, false)) false 2), .node 7 3 [((SmallAtom.mk (some (1, true)) true 0), .node 10 10 [])])])])])])]), ((SmallAtom.mk (some (1, true)) true 3), .node 6 6 [((SmallAtom.mk (some (2, true)) true 5), .node 10 2 [((SmallAtom.mk (some (3, false)) false 0), .node 14 12 [((SmallAtom.mk (some (3, true)) true 4), .node 11 11 [((SmallAtom.mk (some (0, true)) true 5), .node 7 3 [((SmallAtom.mk (some (2, false)) false 0), .node 12 8 [])])])])])])]), ((SmallAtom.mk (some (3, false)) false 1), .node 9 1 [((SmallAtom.mk none false 0), .node 3 0 [((SmallAtom.mk (some (0, false)) false 1), .node 3 2 [((SmallAtom.mk (some (1, true)) true 3), .node 5 0 [((SmallAtom.mk (some (2, false)) false 3), .node 6 6 [((SmallAtom.mk (some (2, true)) true 5), .node 6 4 [])])])]), ((SmallAtom.mk (some (0, false)) false 4), .node 3 2 [((SmallAtom.mk (some (1, true)) true 3), .node 5 0 [((SmallAtom.mk (some (2, false)) false 3), .node 6 6 [((SmallAtom.mk (some (2, true)) true 5), .node 6 4 [])])])])]), ((SmallAtom.mk (some (0, true)) true 0), .node 5 5 [((SmallAtom.mk none false 5), .node 10 2 [((SmallAtom.mk (some (1, true)) true 0), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 3 0 [])])]), ((SmallAtom.mk (some (2, true)) true 5), .node 6 4 [((SmallAtom.mk none false 1), .node 10 2 [((SmallAtom.mk (some (1, true)) true 0), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 11 8 [((SmallAtom.mk (some (3, true)) true 4), .node 9 9 [])])])]), ((SmallAtom.mk none false 4), .node 10 2 [((SmallAtom.mk (some (1, true)) true 0), .node 3 2 [((SmallAtom.mk (some (0, false)) false 3), .node 11 11 [((SmallAtom.mk (some (3, true)) true 5), .node 12 0 [((SmallAtom.mk (some (2, false)) false 0), .node 12 8 [])])])])])])])])])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem hardTree_verified : verifyTree 20 [] hardTree = true := by
  decide

/-- The universal selectable weak-trace budget one is false even for this
small explicit class. This does not disprove any larger linear constant. -/
theorem hardClass_no_one_seed : ¬ SelectableWeakTrace hardClass 1 := by
  rintro ⟨pool,hpool,hcover⟩
  exact verifyTree_sound pool hpool hcover 20 [] hardTree (by simp) hardTree_verified

/-- Finite cardinality bounds VC dimensions by log of the hypothesis count. -/
theorem shatter_card_lower {X : Type} {C : Finset (X → Bool)} {A : Finset X}
    (hA : Shatters (↑C : Set (X → Bool)) A) : 2^A.card ≤ C.card := by
  classical
  have hloc (b : A → Bool) : ∃ g ∈ C, ∀ x : A, g x.val = b x := by
    obtain ⟨g,hg,hfit⟩ := hA (fun x => if hx : x ∈ A then b ⟨x,hx⟩ else false)
    exact ⟨g,hg,fun x => by simpa only [dite_eq_left x.property] using hfit x x.property⟩
  choose f hf hfit using hloc
  have hinj : Function.Injective f := by
    intro a b he
    funext x
    exact (hfit a x).symm.trans ((congrArg (fun g => g x.val) he).trans (hfit b x))
  have hcard : Fintype.card (A → Bool) ≤ C.card := by
    simpa only [Finset.card_univ] using
      (Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset (A → Bool)))
        (fun g _ => hf g) hinj.injOn)
  simpa using hcard

theorem hardClass_vc_two : VCAtMost hardClass 2 := by
  classical
  let C := Finset.univ.image hardRow
  have he : (↑C : Set (Fin 4 → Bool)) = hardClass := by ext g; simp [C,hardClass]
  have hC : C.card ≤ 6 := Finset.card_image_le.trans_eq (by decide)
  intro A hA
  have hpow := shatter_card_lower (he.symm ▸ hA)
  have hle : 2^A.card ≤ 6 := hpow.trans hC
  by_contra hn
  have hcontra : 2^3 ≤ 2^A.card := Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ A.card)
  omega

#print axioms hardTree_verified
#print axioms hardClass_no_one_seed
#print axioms hardClass_vc_two
end SampleCompression.SeedResearch.SmallObstruction

