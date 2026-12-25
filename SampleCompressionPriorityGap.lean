import SampleCompressionSmallBudgetObstruction

/-! The same six-row class has selectable budget exactly two, and no
single global priority order achieves budget two. The latter proof
uses four private three-point samples, not enumeration of all 720 orders. -/
namespace SampleCompression.SeedResearch.SmallObstruction

def specialRows : Finset (Fin 6) := {0,2,3,5}
def privateMask (i : Fin 6) : Nat :=
  match i.val with | 0 => 7 | 2 => 13 | 3 => 14 | 5 => 11 | _ => 0
def privateLabels (i : Fin 6) : Nat := rowBits i &&& privateMask i
def privateSample (i : Fin 6) : Sample (Fin 4) := hardSample (privateMask i) (privateLabels i)

def privateNeighbor (x : Fin 4) : Fin 6 :=
  match x.val with | 0 => 3 | 1 => 2 | 2 => 5 | _ => 0

/-- Every special row has a private three-point sample. The other three
special rows differ from it individually at precisely one of its points. -/
theorem privateSample_data :
    ∀ i : Fin 6, i ∈ specialRows →
      (privateSample i).card = 3 ∧
      hardFitCode i (privateMask i) (privateLabels i) = true ∧
      (∀ j : Fin 6, hardFitCode j (privateMask i) (privateLabels i) = true → j=i) ∧
      (∀ p : Fin 4×Bool, p ∈ privateSample i →
        ∃ j : Fin 6, j ∈ specialRows ∧ j ≠ i ∧
          ∀ q : Fin 4×Bool, q ∈ privateSample i → q ≠ p →
            hardRow i q.1 = hardRow j q.1) := by
  have h1 : ∀ i : Fin 6, i ∈ specialRows → (privateSample i).card = 3 ∧
      hardFitCode i (privateMask i) (privateLabels i) = true := by decide
  have h2 : ∀ i j : Fin 6, i ∈ specialRows →
      hardFitCode j (privateMask i) (privateLabels i) = true → j = i := by decide
  have h3 : ∀ (i : Fin 6) (p : Fin 4×Bool), i ∈ specialRows → p ∈ privateSample i →
      privateNeighbor p.1 ∈ specialRows ∧ privateNeighbor p.1 ≠ i := by decide
  have h4 : ∀ (i : Fin 6) (p q : Fin 4×Bool), i ∈ specialRows →
      p ∈ privateSample i → q ∈ privateSample i → q ≠ p →
      hardRow i q.1 = hardRow (privateNeighbor p.1) q.1 := by decide
  intro i hi
  refine ⟨(h1 i hi).1,(h1 i hi).2,fun j hj => h2 i j hi hj,?_⟩
  intro p hp
  exact ⟨privateNeighbor p.1,(h3 i p hi hp).1,(h3 i p hi hp).2,fun q hq hn => h4 i p q hi hp hq hn⟩

lemma small_sample_weak_fits {X : Type} {C : Finset (X→Bool)} {S : Sample X}
    (hc : C.card ≤ 4) (hs : S.card ≤ 3) (h : WeakLaw C S) :
    ∃ f ∈ C, Fits f S := by
  classical
  rcases (weakLaw_small_pool_iff hc).mp h with hf | ⟨hC,hbad⟩
  · exact hf
  · by_contra hn
    have hwrong (g : X→Bool) (hg : g ∈ C) : ∃ p ∈ S, g p.1 ≠ p.2 := by
      have hh : ¬ Fits g S := fun hfit => hn ⟨g,hg,hfit⟩
      simp only [Fits,not_forall] at hh
      obtain ⟨x,y,hp,he⟩ := hh
      exact ⟨(x,y),hp,he⟩
    choose witness hw hne using hwrong
    let pick (g : ↥C) := witness g.val g.property
    have hinj : Function.Injective pick := by
      intro a b he
      apply Subtype.ext
      have ha : a.val ∈ C.filter (fun g => g (pick a).1 ≠ (pick a).2) :=
        Finset.mem_filter.mpr ⟨a.property,hne a.val a.property⟩
      have hb : b.val ∈ C.filter (fun g => g (pick a).1 ≠ (pick a).2) := by
        rw [he]
        exact Finset.mem_filter.mpr ⟨b.property,hne b.val b.property⟩
      exact Finset.card_le_one.mp (hbad (pick a) (hw a.val a.property)) _ ha _ hb
    have hle : C.attach.card ≤ S.card :=
      Finset.card_le_card_of_injOn pick (fun a _ => hw a.val a.property) hinj.injOn
    rw [Finset.card_attach,hC] at hle
    omega

/-- A fixed global rank means that for each trace cell the representative
has the least rank among all rows in that cell. Every rank is distinct. -/
def GlobalFirst (pool : Sample (Fin 4) → Finset (Fin 4→Bool)) (rank : Fin 6 → Nat) : Prop :=
  Function.Injective rank ∧
    ∀ K i j, hardRow i ∈ pool K →
      correctPoints (hardRow i) K = correctPoints (hardRow j) K → rank i ≤ rank j

/-- Every globally ordered trace selector fails at budget two. The latest
among the four special rows cannot represent its private sample after
observing only two of its three labels. -/
theorem hardClass_global_first_no_two
    {pool : Sample (Fin 4) → Finset (Fin 4→Bool)}
    (hpool : IsTraceSystem hardClass pool) {rank : Fin 6→Nat}
    (hfirst : GlobalFirst pool rank) :
    ¬ (∀ S, Realizable hardClass S → ∃ K : Sample (Fin 4), K ⊆ S ∧
        K.card ≤ 2 ∧ WeakLaw (pool K) S) := by
  classical
  intro hcover
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image specialRows rank (by simp [specialRows])
  obtain ⟨hSc,hfit,huniq,hneighbors⟩ := privateSample_data i hi
  let S := privateSample i
  have hS : Realizable hardClass S :=
    ⟨hardRow i,⟨i,rfl⟩,(hardFit_iff _ _ _).mpr hfit⟩
  obtain ⟨K,hK,hKc,hlaw⟩ := hcover S hS
  have hPc : (pool K).card ≤ 4 :=
    (trace_system_card hpool K).trans ((Nat.pow_le_pow_right (by decide) hKc).trans_eq (by decide))
  obtain ⟨f,hf,hfS⟩ := small_sample_weak_fits hPc (by simpa [S] using hSc.le) hlaw
  obtain ⟨j,rfl⟩ := (hpool K).1 hf
  have hji := huniq j ((hardFit_iff _ _ _).mp hfS)
  subst j
  have hn : ¬ S ⊆ K := by
    intro h
    have hc := Finset.card_le_card h
    change S.card = 3 at hSc
    omega
  obtain ⟨p,hp,hpn⟩ := Finset.not_subset.mp hn
  obtain ⟨j,hj,hjne,hja⟩ := hneighbors p hp
  have he : correctPoints (hardRow i) K = correctPoints (hardRow j) K :=
    trace_agree_of_point_agree fun q hq => hja q (hK hq) (fun e => hpn (e ▸ hq))
  have hle := hfirst.2 K i j hf he
  exact hjne (hfirst.1 (le_antisymm (hmax j hj) hle))

/-- A concrete mask-dependent selector table; labels on the retained
coordinates do not enter the representative choice. -/
def sampleMask (S : Sample (Fin 4)) : Nat :=
  (List.finRange 4).foldl (fun m x =>
    m + if (x,false) ∈ S ∨ (x,true) ∈ S then 2^x.val else 0) 0

def tableRows (S : Sample (Fin 4)) : List (Fin 6) :=
  match sampleMask S with
  | 0 => [5]
  | 1 => [0,4]
  | 2 => [0,1]
  | 3 => [0,1,2,3]
  | 4 => [0,1]
  | 5 => [0,1,3,5]
  | 6 => [0,1,2,5]
  | 8 => [0,2]
  | 9 => [0,1,2,3]
  | 10 => [0,1,2,3]
  | 12 => [0,1,2,4]
  | _ => []

def agreesTable (K : Sample (Fin 4)) (i j : Fin 6) : Bool :=
  (List.finRange 4).all fun x =>
    (!decide ((x,false) ∈ K ∨ (x,true) ∈ K)) || (hardRow i x == hardRow j x)

def fitsTable (S : Sample (Fin 4)) (i : Fin 6) : Bool :=
  (List.finRange 4).all fun x =>
    ((!decide ((x,false) ∈ S)) || (hardRow i x == false)) &&
    ((!decide ((x,true) ∈ S)) || (hardRow i x == true))

lemma agreesTable_iff (K : Sample (Fin 4)) (i j : Fin 6) :
    agreesTable K i j = true ↔ correctPoints (hardRow i) K = correctPoints (hardRow j) K := by
  classical
  unfold agreesTable
  constructor
  · intro he
    apply trace_agree_of_point_agree
    rintro ⟨x,b⟩ hp
    have h := List.all_eq_true.mp he x (by simp)
    have hm : (x,false) ∈ K ∨ (x,true) ∈ K := by cases b <;> simp_all
    simpa [hm] using h
  · intro he
    apply List.all_eq_true.mpr
    intro x hx
    by_cases hm : (x,false) ∈ K ∨ (x,true) ∈ K
    · rcases hm with h | h
      · have hh := trace_eq_label he h
        simp [hh]
      · have hh := trace_eq_label he h
        simp [hh]
    · simp [hm]

lemma fitsTable_iff (S : Sample (Fin 4)) (i : Fin 6) :
    fitsTable S i = true ↔ Fits (hardRow i) S := by
  classical
  unfold fitsTable
  constructor
  · intro h x b hp
    have hh := List.all_eq_true.mp h x (by simp)
    simp only [Bool.and_eq_true] at hh
    cases b
    · simpa [hp] using hh.1
    · simpa [hp] using hh.2
  · intro h
    apply List.all_eq_true.mpr
    intro x _
    simp only [Bool.and_eq_true]
    constructor
    · by_cases hx : (x,false) ∈ S
      · simp [h x false hx]
      · simp [hx]
    · by_cases hx : (x,true) ∈ S
      · simp [h x true hx]
      · simp [hx]

def validTable (K : Sample (Fin 4)) : Bool :=
  ((List.finRange 6).all fun i => (tableRows K).any fun j => agreesTable K j i) &&
  ((tableRows K).all fun i => (tableRows K).all fun j =>
    (!agreesTable K i j) || (i==j))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem validTable_all : ∀ K : Sample (Fin 4), K.card ≤ 2 → validTable K = true := by
  decide

def tableKeys : List (Sample (Fin 4)) :=
  (List.range 16).flatMap fun m =>
    if m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
       m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 12 then
      (List.range 16).map (hardSample m)
    else []

def coverCheck (S : Sample (Fin 4)) : Bool :=
  (!(List.finRange 6).any (fitsTable S)) ||
  tableKeys.any fun K => decide (K ⊆ S ∧ K.card ≤ 2) && (tableRows K).any (fitsTable S)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem coverCheck_all : ∀ S : Sample (Fin 4), coverCheck S = true := by
  decide

noncomputable def tablePool (K : Sample (Fin 4)) : Finset (Fin 4→Bool) :=
  by classical exact if K.card ≤ 2 then (tableRows K).toFinset.image hardRow else tracePool hardClass K

theorem tablePool_is_system : IsTraceSystem hardClass tablePool := by
  classical
  intro K
  by_cases hK : K.card ≤ 2
  · have he : tablePool K = (tableRows K).toFinset.image hardRow := by simp [tablePool,hK]
    rw [he]
    have hv := validTable_all K hK
    unfold validTable at hv
    simp only [Bool.and_eq_true] at hv
    obtain ⟨hc,hu⟩ := hv
    refine ⟨?_,?_,?_⟩
    · intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact ⟨i,rfl⟩
    · rintro g ⟨i,rfl⟩
      have h := List.all_eq_true.mp hc i (by simp)
      obtain ⟨j,hj,hagree⟩ := List.any_eq_true.mp h
      exact ⟨hardRow j,Finset.mem_image.mpr ⟨j,List.mem_toFinset.mpr hj,rfl⟩,
        (agreesTable_iff K j i).mp hagree⟩
    · intro f hf g hg heq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
      have h1 := List.all_eq_true.mp hu i (List.mem_toFinset.mp hi)
      have h2 := List.all_eq_true.mp h1 j (List.mem_toFinset.mp hj)
      have ha := (agreesTable_iff K i j).mpr heq
      simp [ha] at h2
      exact congrArg hardRow h2
  · simpa [tablePool,hK] using tracePool_is_system hardClass K

theorem hardClass_has_two_seed : SelectableWeakTrace hardClass 2 := by
  classical
  refine ⟨tablePool,tablePool_is_system,?_⟩
  rintro S ⟨g,⟨i,rfl⟩,hfit⟩
  have hreal : (List.finRange 6).any (fitsTable S) = true :=
    List.any_eq_true.mpr ⟨i,by simp,(fitsTable_iff S i).mpr hfit⟩
  have h := coverCheck_all S
  unfold coverCheck at h
  rw [hreal] at h
  simp only [Bool.not_true,Bool.false_or] at h
  obtain ⟨K,hKt,hKcode⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hKcode
  obtain ⟨hK,hfitK⟩ := hKcode
  obtain ⟨hKS,hKc⟩ := of_decide_eq_true hK
  obtain ⟨j,hj,hjf⟩ := List.any_eq_true.mp hfitK
  have he : tablePool K = (tableRows K).toFinset.image hardRow := by simp [tablePool,hKc]
  exact ⟨K,hKS,hKc,weakLaw_of_fitting_row
    (by rw [he]; exact Finset.mem_image.mpr ⟨j,List.mem_toFinset.mpr hj,rfl⟩)
    ((fitsTable_iff S j).mp hjf)⟩

#print axioms privateSample_data
#print axioms hardClass_global_first_no_two
#print axioms validTable_all
#print axioms coverCheck_all
#print axioms hardClass_has_two_seed

end SampleCompression.SeedResearch.SmallObstruction

