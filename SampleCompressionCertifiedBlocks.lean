import SampleCompressionGreedyWeakTrace

/-! SC06-E: compressed error blocks, replacing whole error sets by short
two-sided certificates. This sufficient condition addresses replicated
or highly correlated coordinates but is not implied by VC dimension alone. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

/-- A block certificate records enough trace to recover the entire error set
of a selected hypothesis within the current version space. A hypothesis
agreeing with the sample on the certificate avoids that entire error set. -/
def ErrorBlockCertificate (H : Set (X → Bool)) (S U T : Sample X)
    (g : X → Bool) : Prop :=
  T ⊆ S ∧
  (∀ f ∈ H, Fits f U → correctPoints f T = correctPoints g T →
    deviations f S = deviations g S) ∧
  (∀ f ∈ H, Fits f U → Fits f T →
    Disjoint (deviations g S) (deviations f S))

def UniformErrorBlocks (H : Set (X → Bool)) (S K0 : Sample X) (r : ℕ) : Prop :=
  ∀ U : Sample X, K0 ⊆ U → U ⊆ S →
    ∃ g ∈ H, Fits g U ∧ ∃ T : Sample X, T.card ≤ r ∧ ErrorBlockCertificate H S U T g

lemma correctPoints_mono_eq {f g : X → Bool} {K T : Sample X}
    (hTK : T ⊆ K) (he : correctPoints f K = correctPoints g K) :
    correctPoints f T = correctPoints g T := by
  classical
  ext p
  constructor <;> intro hp
  · obtain ⟨hpT,hpf⟩ := Finset.mem_filter.mp hp
    have hpK : p ∈ correctPoints f K := Finset.mem_filter.mpr ⟨hTK hpT,hpf⟩
    rw [he] at hpK
    exact Finset.mem_filter.mpr ⟨hpT,(Finset.mem_filter.mp hpK).2⟩
  · obtain ⟨hpT,hpg⟩ := Finset.mem_filter.mp hp
    have hpK : p ∈ correctPoints g K := Finset.mem_filter.mpr ⟨hTK hpT,hpg⟩
    rw [← he] at hpK
    exact Finset.mem_filter.mpr ⟨hpT,(Finset.mem_filter.mp hpK).2⟩

/-- Four compressed, disjoint maximal-or-nonmaximal blocks suffice. Unlike
the previous bounded-error theorem, block size can be arbitrarily large.
Only the size of its certificate is charged. -/
theorem weak_trace_of_certified_blocks {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} {S K0 : Sample X} {r : ℕ}
    (hpool : IsTraceSystem H pool) (hS : Realizable H S) (hK0 : K0 ⊆ S)
    (hblocks : UniformErrorBlocks H S K0 r) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ K0.card+4*r ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  let pick (U : Sample X) : (X → Bool) × Sample X :=
    if h : K0 ⊆ U ∧ U ⊆ S then
      (Classical.choose (hblocks U h.1 h.2),
       Classical.choose (Classical.choose_spec (hblocks U h.1 h.2)).2.2)
    else (target,∅)
  have hpick (U : Sample X) (h0 : K0 ⊆ U) (hU : U ⊆ S) :
      (pick U).1 ∈ H ∧ Fits (pick U).1 U ∧ (pick U).2.card ≤ r ∧
        ErrorBlockCertificate H S U (pick U).2 (pick U).1 := by
    let h := hblocks U h0 hU
    have h' := Classical.choose_spec h
    have h'' := Classical.choose_spec h'.2.2
    have hp : K0 ⊆ U ∧ U ⊆ S := ⟨h0,hU⟩
    simpa only [pick,dite_eq_left hp] using And.intro h'.1 (And.intro h'.2.1 h'')
  let seed : ℕ → Sample X := Nat.rec K0 (fun _ U => U ∪ (pick U).2)
  have hsuc (n : ℕ) : seed (n+1) = seed n ∪ (pick (seed n)).2 := rfl
  have hmono : Monotone seed := monotone_nat_of_le_succ fun n => by
    rw [hsuc]
    exact Finset.subset_union_left
  have hzero (n : ℕ) : K0 ⊆ seed n := hmono (Nat.zero_le n)
  have hsub (n : ℕ) : seed n ⊆ S := by
    induction n with
    | zero => exact hK0
    | succ n ih =>
      have hT := (hpick (seed n) (hzero n) ih).2.2.2.1
      rw [hsuc]
      exact Finset.union_subset ih hT
  have hcard (n : ℕ) : (seed n).card ≤ K0.card+n*r := by
    induction n with
    | zero => change K0.card ≤ _; simp
    | succ n ih =>
      have hb := (hpick (seed n) (hzero n) (hsub n)).2.2.1
      rw [hsuc]
      exact (Finset.card_union_le _ _).trans (by rw [Nat.succ_mul]; omega)
  let K := seed 4
  let D (i : Fin 4) := deviations (pick (seed i.val)).1 S
  have hTK (i : Fin 4) : (pick (seed i.val)).2 ⊆ K := by
    have h1 : (pick (seed i.val)).2 ⊆ seed (i.val+1) := by rw [hsuc]; exact Finset.subset_union_right
    exact h1.trans (hmono (by omega : i.val+1 ≤ 4))
  have hpair {i j : Fin 4} {p : X × Bool} (hi : p ∈ D i) (hj : p ∈ D j) : i = j := by
    have help (a b : Fin 4) (hab : a.val < b.val) (ha : p ∈ D a) (hb : p ∈ D b) : False := by
      have h1 : (pick (seed a.val)).2 ⊆ seed (a.val+1) := by
        rw [hsuc]
        exact Finset.subset_union_right
      have hT : (pick (seed a.val)).2 ⊆ seed b.val := h1.trans (hmono (by omega : a.val+1 ≤ b.val))
      obtain ⟨hg,hfit,_,_⟩ := hpick (seed b.val) (hzero _) (hsub _)
      have hfitU : Fits (pick (seed b.val)).1 (seed a.val) :=
        fun x y hxy => hfit x y (hmono (by omega : a.val ≤ b.val) hxy)
      have hfitT : Fits (pick (seed b.val)).1 (pick (seed a.val)).2 :=
        fun x y hxy => hfit x y (hT hxy)
      have hd := (hpick (seed a.val) (hzero _) (hsub _)).2.2.2.2.2 _ hg hfitU hfitT
      exact Finset.disjoint_left.mp hd ha hb
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (help i j h hi hj).elim
    · exact Fin.ext h
    · exact (help j i h hj hi).elim
  have hchoose (i : Fin 4) : ∃ f ∈ pool K, deviations f S = D i := by
    obtain ⟨hg,hfit,_,hcert⟩ := hpick (seed i.val) (hzero _) (hsub _)
    obtain ⟨f,hf,he⟩ := (hpool K).2.1 _ hg
    have hfH := (hpool K).1 hf
    have hfU := trace_fit_transfer he (hmono (by omega : i.val ≤ 4)) hfit
    exact ⟨f,hf,hcert.2.1 f hfH hfU (correctPoints_mono_eq (hTK i) he)⟩
  choose f hf hfe using hchoose
  refine ⟨K,hsub 4,hcard 4,?_⟩
  by_cases hE : ∃ i, D i = ∅
  · obtain ⟨i,hi⟩ := hE
    apply weakLaw_of_fitting_row (hf i)
    intro x y hp
    by_contra hn
    have hmem : (x,y) ∈ deviations (f i) S := Finset.mem_filter.mpr ⟨hp,Ne.symm hn⟩
    rw [hfe i,hi] at hmem
    exact Finset.notMem_empty _ hmem
  · have hfinj : Function.Injective f := by
      intro i j he
      obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hE ⟨i,h⟩)
      have hj : p ∈ D j := by rw [← hfe i,he,hfe j] at hp; exact hp
      have hi : p ∈ D i := by rw [← hfe j,← he,hfe i] at hj; exact hj
      exact hpair hi hj
    let C := Finset.univ.image f
    have hCc : C.card = 4 := by rw [Finset.card_image_of_injective _ hfinj,Finset.card_univ,Fintype.card_fin]
    have hCP : C ⊆ pool K := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact hf i
    have hCn : C.Nonempty := Finset.card_pos.mp (by omega)
    refine weakLaw_of_subpool hCP hCn ?_
    intro p hp
    have hbad : (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro g hg j hj
      obtain ⟨hgC,hgn⟩ := Finset.mem_filter.mp hg
      obtain ⟨hjC,hjn⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hjC
      have hgi : p ∈ D i := by
        rw [← hfe i]
        exact Finset.mem_filter.mpr ⟨hp,Ne.symm hgn⟩
      have hgj : p ∈ D k := by
        rw [← hfe k]
        exact Finset.mem_filter.mpr ⟨hp,Ne.symm hjn⟩
      exact congrArg f (hpair hgi hgj)
    have hsum : (C.filter (fun g => g p.1 = p.2)).card + (C.filter (fun g => g p.1 ≠ p.2)).card = C.card :=
      Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1 = p.2)
    omega

/-- The unrestricted finite-domain conjecture reduces to finding short
initial seeds and certified error blocks, rather than materializing large
entire disagreement sets. -/
def FiniteUniformCertifiedBlocks : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → ∀ S, Realizable H S →
      ∃ K0 : Sample X, K0 ⊆ S ∧ K0.card ≤ A*d ∧ UniformErrorBlocks H S K0 (A*d)

theorem selectable_trace_of_certified_blocks (h : FiniteUniformCertifiedBlocks.{u}) :
    FiniteSelectableWeakTrace.{u} := by
  obtain ⟨A,hA⟩ := h
  refine ⟨5*A,?_⟩
  intro X hX H d hpos hd
  refine ⟨tracePool H,tracePool_is_system H,?_⟩
  intro S hS
  obtain ⟨K0,hK0,hK0c,hblocks⟩ := hA X hX H d hpos hd S hS
  obtain ⟨K,hK,hKc,hlaw⟩ := weak_trace_of_certified_blocks (tracePool_is_system H) hS hK0 hblocks
  exact ⟨K,hK,hKc.trans (by rw [Nat.mul_assoc]; omega),hlaw⟩

theorem linear_of_certified_blocks (h : FiniteUniformCertifiedBlocks.{u}) :
    LinearSampleCompression.{u} :=
  linear_of_finite_selectable_trace (selectable_trace_of_certified_blocks h)

#print axioms weak_trace_of_certified_blocks
#print axioms linear_of_certified_blocks
end SampleCompression.SeedResearch

