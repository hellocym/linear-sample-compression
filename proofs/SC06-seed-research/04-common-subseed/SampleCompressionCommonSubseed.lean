import SampleCompressionVCOneWeakTrace

/-! Uniform finite lists and common-subseed pools. The construction is still
a hypothesis; the coding bound is unconditional once that hypothesis holds. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u}

noncomputable def subseedPool (A : Sample X → Finset (X → Bool))
    (K : Sample X) : Finset (X → Bool) :=
  by classical exact K.powerset.biUnion A

theorem mem_subseedPool_iff {A : Sample X → Finset (X → Bool)} {K : Sample X}
    {g : X → Bool} : g ∈ subseedPool A K ↔ ∃ T ⊆ K, g ∈ A T := by
  classical
  unfold subseedPool
  simp only [Finset.mem_biUnion,Finset.mem_powerset]

theorem subseedPool_card (A : Sample X → Finset (X → Bool)) (K : Sample X)
    (t : ℕ) (hA : ∀ T ⊆ K, (A T).card ≤ 2^t) :
    (subseedPool A K).card ≤ 2^(K.card+t) := by
  classical
  unfold subseedPool
  calc
    _ ≤ ∑ T ∈ K.powerset, (A T).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ K.powerset, 2^t :=
      Finset.sum_le_sum fun T hT => hA T (Finset.mem_powerset.mp hT)
    _ = 2^(K.card+t) := by simp [Finset.card_powerset, Nat.pow_add]

theorem subseedPool_mono (A : Sample X → Finset (X → Bool)) {K L : Sample X}
    (hKL : K ⊆ L) : subseedPool A K ⊆ subseedPool A L := by
  classical
  intro g hg
  obtain ⟨T,hT,hgT⟩ := Finset.mem_biUnion.mp hg
  exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_powerset.mpr
    ((Finset.mem_powerset.mp hT).trans hKL), hgT⟩

/-- Each trace cell may contribute up to 2^t proper representatives. -/
def IsTraceList (H : Set (X → Bool)) (lists : Sample X → Sample X → Finset (X → Bool))
    (t : ℕ) : Prop :=
  ∀ K, (∀ T ⊆ K, (lists K T).card ≤ 2^t ∧
    ∀ g ∈ lists K T, g ∈ H ∧ correctPoints g K = T) ∧
    ∀ g ∈ H, (lists K (correctPoints g K)).Nonempty

theorem compressible_of_trace_lists {H : Set (X → Bool)} {r t : ℕ}
    (lists : Sample X → Sample X → Finset (X → Bool))
    (hlist : IsTraceList H lists t)
    (hcover : ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧
      WeakLaw (subseedPool (lists K) K) S) :
    Compressible H (15*(r+8*(r+t))+3) := by
  apply compressible_of_weak_pool
  refine ⟨fun K => subseedPool (lists K) K, ?_⟩
  intro S hs
  obtain ⟨K,hKS,hKr,hlaw⟩ := hcover S hs
  refine ⟨K,hKS,hKr,?_,weakOn_of_law hlaw⟩
  exact (subseedPool_card (lists K) K t (fun T hT => ((hlist K).1 T hT).1)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hKr t))

/-- A single common seed and fixed learner lists: no access to S at decoding. -/
theorem compressible_of_subseed_lists {H : Set (X → Bool)} {r t : ℕ}
    (A : Sample X → Finset (X → Bool))
    (hA : ∀ T : Sample X, T.card ≤ r → (A T).card ≤ 2^t)
    (hcover : ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧
      WeakLaw (subseedPool A K) S) :
    Compressible H (15*(r+8*(r+t))+3) := by
  apply compressible_of_weak_pool
  refine ⟨subseedPool A, ?_⟩
  intro S hs
  obtain ⟨K,hKS,hKr,hlaw⟩ := hcover S hs
  refine ⟨K,hKS,hKr,?_,weakOn_of_law hlaw⟩
  exact (subseedPool_card A K t (fun T hTK => hA T
    ((Finset.card_le_card hTK).trans hKr))).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hKr t))

def FiniteCommonSubseed : Prop :=
  ∃ a b : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d →
    ∃ A : Sample X → Finset (X → Bool),
      (∀ T : Sample X, T.card ≤ a*d → (A T).card ≤ 2^(b*d)) ∧
      ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ a*d ∧
        WeakLaw (subseedPool A K) S

theorem linear_of_finite_common_subseed (h : FiniteCommonSubseed.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨a,b,hab⟩ := h
  apply SampleCompression.Compactness.linear_iff_finite.mpr
  refine ⟨135*a+120*b+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa using compress_zero hd
  have hp := Nat.pos_of_ne_zero hz
  obtain ⟨A,hA,hcov⟩ := hab X hX H d hp hd
  apply compressible_mono (compressible_of_subseed_lists A hA hcov)
  calc
    15*(a*d+8*(a*d+b*d))+3 ≤ 15*(a*d+8*(a*d+b*d))+3*d := by omega
    _ = (135*a+120*b+3)*d := by ring

/-- Without restrictions on the learner lists this is another equivalent
formulation, not an unconditional new bound. A decoder supplies a singleton
list, already fitting at the encoded seed itself. -/
theorem finite_common_subseed_of_linear (h : LinearSampleCompression.{u}) :
    FiniteCommonSubseed.{u} := by
  classical
  obtain ⟨a,ha⟩ := h
  refine ⟨a,0,?_⟩
  intro X hX H d hp hd
  obtain ⟨enc,dec,hok⟩ := ha X H d hd
  refine ⟨fun T => {dec T},by simp,?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨enc S,hsub,hcard,weakLaw_of_fitting_row ?_ hfit⟩
  exact Finset.mem_biUnion.mpr ⟨enc S,Finset.mem_powerset.mpr Finset.Subset.rfl,
    Finset.mem_singleton_self _⟩

theorem finite_common_subseed_iff_linear :
    FiniteCommonSubseed.{u} ↔ LinearSampleCompression.{u} :=
  ⟨linear_of_finite_common_subseed,finite_common_subseed_of_linear⟩

#print axioms finite_common_subseed_iff_linear
#print axioms subseedPool_card
#print axioms subseedPool_mono
#print axioms compressible_of_trace_lists
#print axioms linear_of_finite_common_subseed
end SampleCompression.SeedResearch
