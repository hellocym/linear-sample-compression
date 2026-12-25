import SampleCompressionAdaptivePool
import Mathlib.Data.Fintype.BigOperators

/-! SC06-E: weak candidate pools. Each subset of a sample is approximated on
at least three quarters of its points by some candidate. An error-triggered
weighted vote with explicit correction labels never needs to record a point
twice. A pool of size 2^t therefore uses at most 8t correction examples. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u}

noncomputable def correctPoints (g : X → Bool) (T : Sample X) : Sample X :=
  by classical exact T.filter (fun p => g p.1 = p.2)

noncomputable def wWeight (g : X → Bool) (T : Sample X) : ℕ :=
  2^(correctPoints g T).card

noncomputable def wTotal (C : Finset (X → Bool)) (T : Sample X) : ℕ :=
  ∑ g ∈ C, wWeight g T

noncomputable def wVotes (C : Finset (X → Bool)) (T : Sample X) (x : X) (b : Bool) : ℕ :=
  by classical exact ∑ g ∈ C.filter (fun g => g x = b), wWeight g T

noncomputable def wMajority (C : Finset (X → Bool)) (T : Sample X) (x : X) : Bool :=
  decide (wVotes C T x false ≤ wVotes C T x true)

lemma wVotes_sum (C : Finset (X → Bool)) (T : Sample X) (x : X) :
    wVotes C T x false + wVotes C T x true = wTotal C T := by
  classical
  have he : C.filter (fun g => ¬g x = false) = C.filter (fun g => g x = true) := by
    ext g
    cases hx : g x <;> simp [hx]
  have h := Finset.sum_filter_add_sum_filter_not C (fun g => g x = false) (fun g => wWeight g T)
  rw [he] at h
  exact h

lemma wTotal_insert (C : Finset (X → Bool)) (T : Sample X) (x : X) (b : Bool)
    [DecidableEq (X × Bool)] (hn : (x,b) ∉ T) :
    wTotal C (insert (x,b) T) = wTotal C T + wVotes C T x b := by
  classical
  have he (g : X → Bool) :
      wWeight g (insert (x,b) T) = wWeight g T + (if g x = b then wWeight g T else 0) := by
    by_cases h : g x = b
    · have hc : correctPoints g (insert (x,b) T) = insert (x,b) (correctPoints g T) := by
        ext p
        simp only [correctPoints,Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp,hfit⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hp,hfit⟩
        · rintro (rfl | ⟨hp,hfit⟩)
          · exact ⟨Or.inl rfl,h⟩
          · exact ⟨Or.inr hp,hfit⟩
      have hnot : (x,b) ∉ correctPoints g T := fun hh => hn (Finset.mem_filter.mp hh).1
      rw [wWeight,hc,Finset.card_insert_of_notMem hnot,Nat.pow_succ,ite_eq_left h,wWeight]
      omega
    · have hc : correctPoints g (insert (x,b) T) = correctPoints g T := by
        ext p
        simp only [correctPoints,Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp,hfit⟩
          · exact (h hfit).elim
          · exact ⟨hp,hfit⟩
        · rintro ⟨hp,hfit⟩
          exact ⟨Or.inr hp,hfit⟩
      simp [wWeight,hc,h]
  unfold wTotal wVotes
  simp only [he,Finset.sum_add_distrib,Finset.sum_filter]

lemma w_mistake (C : Finset (X → Bool)) (T : Sample X) (x : X) (b : Bool)
    [DecidableEq (X × Bool)] (hn : (x,b) ∉ T) (hm : wMajority C T x ≠ b) :
    2 * wTotal C (insert (x,b) T) ≤ 3 * wTotal C T := by
  rw [wTotal_insert C T x b hn]
  have hsum := wVotes_sum C T x
  cases b
  · simp [wMajority] at hm
    omega
  · simp [wMajority] at hm
    omega

/-- Arithmetic: a 3/4-correct row gives an exponential lower bound on weight. -/
lemma weak_weight_budget {n c M W : ℕ} (hc : 3*n ≤ 4*c)
    (hw : 2^c ≤ W) (hW : 2^n*W ≤ 3^n*M) : 2^n ≤ M^8 := by
  have h1 : 2^(n+c) ≤ 3^n*M := by
    rw [Nat.pow_add]
    exact (Nat.mul_le_mul_left _ hw).trans hW
  have h2 := Nat.pow_le_pow_left h1 4
  have h3 : 2^(7*n) ≤ 81^n*M^4 := by
    calc
      2^(7*n) ≤ 2^((n+c)*4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(n+c))^4 := by rw [Nat.pow_mul]
      _ ≤ (3^n*M)^4 := h2
      _ = 81^n*M^4 := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm n 4,Nat.pow_mul]
  have h4 := Nat.pow_le_pow_left h3 2
  have h5 : (2*81^2)^n ≤ (128^2)^n := Nat.pow_le_pow_left (by decide) _
  have h6 : 2^n * 81^(n*2) ≤ 81^(n*2)*M^8 := by
    calc
      2^n * 81^(n*2) = (2*81^2)^n := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm 2 n]
      _ ≤ (128^2)^n := h5
      _ = (2^(7*n))^2 := by
        change (2^14)^n = (2^(7*n))^2
        rw [← Nat.pow_mul,← Nat.pow_mul]
        congr 1
        omega
      _ ≤ (81^n*M^4)^2 := h4
      _ = 81^(n*2)*M^8 := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  rw [Nat.mul_comm (2^n)] at h6
  exact Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos (by decide))

def WeakOn (C : Finset (X → Bool)) (S : Sample X) : Prop :=
  ∀ T : Sample X, T ⊆ S → ∃ g ∈ C, 3*T.card ≤ 4*(correctPoints g T).card

lemma weak_count_bound {C : Finset (X → Bool)} {S T : Sample X} {t : ℕ}
    (hw : WeakOn C S) (hsub : T ⊆ S) (hC : C.card ≤ 2^t)
    (hW : 2^T.card * wTotal C T ≤ 3^T.card*C.card) : T.card ≤ 8*t := by
  classical
  obtain ⟨g,hg,hc⟩ := hw T hsub
  have hweight : 2^(correctPoints g T).card ≤ wTotal C T :=
    Finset.single_le_sum (f := fun g => wWeight g T) (fun _ _ => Nat.zero_le _) hg
  have hb := weak_weight_budget hc hweight hW
  have hh : 2^T.card ≤ 2^(8*t) := calc
    _ ≤ C.card^8 := hb
    _ ≤ (2^t)^8 := Nat.pow_le_pow_left hC 8
    _ = _ := by rw [← Nat.pow_mul,Nat.mul_comm t 8]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

/-- Grow the correction set by actual errors outside the already kept
points. Consequently no mistake point ever needs to be transmitted twice. -/
lemma weak_extend [DecidableEq X] (C : Finset (X → Bool)) (S : Sample X) (n : ℕ)
    (T : Sample X) (hTS : T ⊆ S) (hn : S.card - T.card ≤ n)
    (hW : 2^T.card*wTotal C T ≤ 3^T.card*C.card) :
    ∃ U : Sample X, U ⊆ S ∧ Fits (wMajority C U) (S \ U) ∧
      2^U.card*wTotal C U ≤ 3^U.card*C.card := by
  classical
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hf : Fits (wMajority C T) (S \ T)
    · exact ⟨T,hTS,hf,hW⟩
    · simp only [Fits,not_forall] at hf
      obtain ⟨x,b,hp,he⟩ := hf
      obtain ⟨hpS,hpT⟩ := Finset.mem_sdiff.mp hp
      let T' := insert (x,b) T
      have hT' : T' ⊆ S := Finset.insert_subset_iff.mpr ⟨hpS,hTS⟩
      have hcard : T'.card = T.card+1 := Finset.card_insert_of_notMem hpT
      have hlt : S.card-T'.card < n := by
        have hh := Finset.card_le_card hT'
        omega
      have hmist := w_mistake C T x b hpT he
      have hW' : 2^T'.card*wTotal C T' ≤ 3^T'.card*C.card := calc
        2^T'.card*wTotal C T' = 2^T.card*(2*wTotal C T') := by rw [hcard,Nat.pow_succ,Nat.mul_assoc]
        _ ≤ 2^T.card*(3*wTotal C T) := Nat.mul_le_mul_left _ hmist
        _ = 3*(2^T.card*wTotal C T) := by ring
        _ ≤ 3*(3^T.card*C.card) := Nat.mul_le_mul_left _ hW
        _ = 3^T'.card*C.card := by rw [hcard,Nat.pow_succ]; ring
      exact ih _ hlt T' hT' le_rfl hW'

theorem weak_pool_key {H : Set (X → Bool)} {S : Sample X} {C : Finset (X → Bool)} {t : ℕ}
    (hS : Realizable H S) (hw : WeakOn C S) (hC : C.card ≤ 2^t) :
    ∃ U : Sample X, U ⊆ S ∧ U.card ≤ 8*t ∧ Fits (writeKey (wMajority C U) U) S := by
  classical
  have hW : 2^(∅ : Sample X).card*wTotal C ∅ ≤ 3^(∅ : Sample X).card*C.card := by
    simp [wTotal,wWeight,correctPoints]
  obtain ⟨U,hU,hfit,hW⟩ := weak_extend C S S.card ∅ (Finset.empty_subset _) (by simp) hW
  exact ⟨U,hU,weak_count_bound hw hU hC hW,override_fits hS hU hfit⟩

/-- A weak pool requires no perfectly consistent candidate; only a 3/4
average-agreement witness on each subset. -/
def WeakSeedPool (H : Set (X → Bool)) (r t : ℕ) : Prop :=
  ∃ pool : Sample X → Finset (X → Bool),
    ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧
      (pool K).card ≤ 2^t ∧ WeakOn (pool K) S

theorem two_part_of_weak_pool {H : Set (X → Bool)} {r t : ℕ}
    (h : WeakSeedPool H r t) : TwoPartCompressible H (r+8*t) := by
  classical
  obtain ⟨pool,hpool⟩ := h
  let dec (p : Sample X × Sample X) := writeKey (wMajority (pool p.1) p.2) p.2
  have pick : ∀ S, Realizable H S → ∃ P : Sample X × Sample X,
      P.1 ⊆ S ∧ P.2 ⊆ S ∧ P.1.card+P.2.card ≤ r+8*t ∧ Fits (dec P) S := by
    intro S hs
    obtain ⟨K,hK,hKr,hC,hw⟩ := hpool S hs
    obtain ⟨U,hU,hUt,hfit⟩ := weak_pool_key hs hw hC
    exact ⟨(K,U),hK,hU,Nat.add_le_add hKr hUt,hfit⟩
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else (∅,∅), dec,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

theorem compressible_of_weak_pool {H : Set (X → Bool)} {r t : ℕ}
    (h : WeakSeedPool H r t) : Compressible H (15*(r+8*t)+3) := by
  have hc := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (twoPart_side (two_part_of_weak_pool h))
  exact compressible_mono hc (by omega)

#print axioms weak_weight_budget
#print axioms weak_pool_key
#print axioms two_part_of_weak_pool
#print axioms compressible_of_weak_pool

/-- An integer-valued law on the candidates whose per-point error is at most
one quarter. Rational laws can be rescaled to integer masses. -/
def WeakLaw (C : Finset (X → Bool)) (S : Sample X) : Prop :=
  ∃ w : (X → Bool) → ℕ, 0 < ∑ g ∈ C, w g ∧
    ∀ p ∈ S, 3*(∑ g ∈ C, w g) ≤ 4*(∑ g ∈ C.filter (fun g => g p.1 = p.2), w g)

theorem weakOn_of_law {C : Finset (X → Bool)} {S : Sample X}
    (h : WeakLaw C S) : WeakOn C S := by
  classical
  obtain ⟨w,hw,hp⟩ := h
  intro T hTS
  have hsum : (∑ p ∈ T, ∑ g ∈ C.filter (fun g => g p.1 = p.2), w g) =
      ∑ g ∈ C, (correctPoints g T).card * w g := by
    calc
      _ = ∑ p ∈ T, ∑ g ∈ C, if g p.1 = p.2 then w g else 0 := by simp only [Finset.sum_filter]
      _ = ∑ g ∈ C, ∑ p ∈ T, if g p.1 = p.2 then w g else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [← Finset.sum_filter]
        simp [correctPoints]
  have hmass : 3*T.card*(∑ g ∈ C, w g) ≤ 4*(∑ g ∈ C, (correctPoints g T).card * w g) := by
    calc
      _ = ∑ _p ∈ T, 3*(∑ g ∈ C, w g) := by simp [Nat.mul_assoc,Nat.mul_left_comm]
      _ ≤ ∑ p ∈ T, 4*(∑ g ∈ C.filter (fun g => g p.1 = p.2), w g) :=
        Finset.sum_le_sum fun p hpt => hp p (hTS hpt)
      _ = _ := by rw [← Finset.mul_sum,hsum]
  by_contra hh
  push Not at hh
  have hstrict : ∀ g ∈ C, 4*(correctPoints g T).card+1 ≤ 3*T.card := by
    intro g hg
    have h := hh g hg
    omega
  have hbad : 4*(∑ g ∈ C, (correctPoints g T).card * w g) + (∑ g ∈ C, w g) ≤
      3*T.card*(∑ g ∈ C, w g) := by
    calc
      _ = ∑ g ∈ C, (4*(correctPoints g T).card+1) * w g := by
        simp only [Nat.add_mul,Nat.one_mul,Finset.sum_add_distrib,Nat.mul_assoc,← Finset.mul_sum]
      _ ≤ ∑ g ∈ C, (3*T.card)*w g :=
        Finset.sum_le_sum fun g hg => Nat.mul_le_mul_right _ (hstrict g hg)
      _ = _ := by rw [Finset.mul_sum]
  omega

/-- Nonempty trace cells and a fixed representative of each cell. -/
noncomputable def traceCells (H : Set (X → Bool)) (K : Sample X) : Finset (Sample X) :=
  by classical exact K.powerset.filter (fun A => ∃ g ∈ H, correctPoints g K = A)

lemma traceCell_exists {H : Set (X → Bool)} {K : Sample X}
    (A : ↥(traceCells H K)) : ∃ g ∈ H, correctPoints g K = A.val := by
  classical
  have ha := A.property
  unfold traceCells at ha
  exact (Finset.mem_filter.mp ha).2

noncomputable def traceRep (H : Set (X → Bool)) (K : Sample X)
    (A : ↥(traceCells H K)) : X → Bool := Classical.choose (traceCell_exists A)

noncomputable def tracePool (H : Set (X → Bool)) (K : Sample X) : Finset (X → Bool) :=
  by classical exact (traceCells H K).attach.image (traceRep H K)

theorem tracePool_card (H : Set (X → Bool)) (K : Sample X) :
    (tracePool H K).card ≤ 2^K.card := by
  classical
  unfold tracePool
  calc
    _ ≤ (traceCells H K).attach.card := Finset.card_image_le
    _ = (traceCells H K).card := Finset.card_attach
    _ ≤ K.powerset.card := by
      unfold traceCells
      exact Finset.card_filter_le _ _
    _ = _ := Finset.card_powerset _

theorem tracePool_subset (H : Set (X → Bool)) (K : Sample X) :
    ↑(tracePool H K) ⊆ H := by
  classical
  intro g hg
  change g ∈ tracePool H K at hg
  unfold tracePool at hg
  obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hg
  exact (Classical.choose_spec (traceCell_exists A)).1

theorem tracePool_has_representative {H : Set (X → Bool)} (K : Sample X)
    {g : X → Bool} (hg : g ∈ H) :
    ∃ f ∈ tracePool H K, correctPoints f K = correctPoints g K := by
  classical
  have ha : correctPoints g K ∈ traceCells H K := by
    unfold traceCells
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),g,hg,rfl⟩
  let A : ↥(traceCells H K) := ⟨correctPoints g K,ha⟩
  refine ⟨traceRep H K A,?_,(Classical.choose_spec (traceCell_exists A)).2⟩
  unfold tracePool
  exact Finset.mem_image.mpr ⟨A,Finset.mem_attach _ _,rfl⟩

/-- A seed with O(d) points giving per-point weak agreement in a fixed trace
representative pool is sufficient for O(d) no-auxiliary-information compression.
This is a concrete remaining construction problem, not a universal claim. -/
theorem compressible_of_weak_trace {H : Set (X → Bool)} {r : ℕ}
    (h : ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧
      WeakLaw (tracePool H K) S) : Compressible H (135*r+3) := by
  have hs : WeakSeedPool H r r := by
    refine ⟨tracePool H,?_⟩
    intro S hs
    obtain ⟨K,hKS,hKr,hlaw⟩ := h S hs
    exact ⟨K,hKS,hKr,(tracePool_card H K).trans (Nat.pow_le_pow_right (by decide) hKr),
      weakOn_of_law hlaw⟩
  have ht := compressible_of_weak_pool hs
  exact compressible_mono ht (by omega)

#print axioms weakOn_of_law
#print axioms tracePool_card
#print axioms compressible_of_weak_trace


/-- The remaining weak-trace construction may be proved only on finite
domains; compactness supplies the full arbitrary-domain theorem. -/
def FiniteWeakTraceConstruction : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → ∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ A*d ∧ WeakLaw (tracePool H K) S

theorem linear_of_finite_weak_trace (h : FiniteWeakTraceConstruction.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := h
  apply SampleCompression.Compactness.linear_iff_finite.mpr
  refine ⟨135*A+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa using compress_zero hd
  have hpos : 0 < d := Nat.pos_of_ne_zero hz
  have hc := compressible_of_weak_trace (hA X hX H d hpos hd)
  apply compressible_mono hc
  calc
    135*(A*d)+3 ≤ 135*(A*d)+3*d := by omega
    _ = (135*A+3)*d := by ring

#print axioms tracePool_subset
#print axioms tracePool_has_representative
#print axioms linear_of_finite_weak_trace

end SampleCompression.SeedResearch

