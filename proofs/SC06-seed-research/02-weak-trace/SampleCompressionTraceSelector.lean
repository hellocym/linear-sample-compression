import SampleCompressionLocalTrace

/-! Permit designing a fixed trace selector for H, rather than forcing a
particular arbitrary choice. Selectors depend only on H and the retained
seed, never on the original sample. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u}

def IsTraceSystem (H : Set (X → Bool)) (pool : Sample X → Finset (X → Bool)) : Prop :=
  ∀ K, (↑(pool K) : Set (X → Bool)) ⊆ H ∧
    (∀ g ∈ H, ∃ f ∈ pool K, correctPoints f K = correctPoints g K) ∧
    Set.InjOn (fun g => correctPoints g K) (↑(pool K) : Set (X → Bool))

theorem trace_system_card {H : Set (X → Bool)} {pool : Sample X → Finset (X → Bool)}
    (hpool : IsTraceSystem H pool) (K : Sample X) : (pool K).card ≤ 2^K.card := by
  classical
  have h := hpool K
  have hs : (pool K).card ≤ K.powerset.card := by
    apply Finset.card_le_card_of_injOn (fun g => correctPoints g K)
    · intro g hg
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · exact h.2.2
  exact hs.trans_eq (Finset.card_powerset _)

theorem tracePool_is_system (H : Set (X → Bool)) : IsTraceSystem H (tracePool H) := by
  classical
  intro K
  refine ⟨tracePool_subset H K,fun g hg => tracePool_has_representative K hg,?_⟩
  intro g hg f hf he
  change g ∈ tracePool H K at hg
  change f ∈ tracePool H K at hf
  unfold tracePool at hg hf
  obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hf
  have ha : correctPoints (traceRep H K A) K = A.val :=
    (Classical.choose_spec (traceCell_exists A)).2
  have hb : correctPoints (traceRep H K B) K = B.val :=
    (Classical.choose_spec (traceCell_exists B)).2
  have hAB : A = B := Subtype.ext ((ha.symm.trans he).trans hb)
  rw [hAB]

/-- Main sufficient target with a flexible fixed selector. No global fixed
order is imposed, but all pools are chosen uniformly before seeing S. -/
def FiniteSelectableWeakTrace : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d →
      ∃ pool : Sample X → Finset (X → Bool), IsTraceSystem H pool ∧
        ∀ S, Realizable H S →
          ∃ K : Sample X, K ⊆ S ∧ K.card ≤ A*d ∧ WeakLaw (pool K) S

theorem linear_of_finite_selectable_trace (h : FiniteSelectableWeakTrace.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := h
  apply SampleCompression.Compactness.linear_iff_finite.mpr
  refine ⟨135*A+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa using compress_zero hd
  have hpos : 0 < d := Nat.pos_of_ne_zero hz
  obtain ⟨pool,hpool,hcover⟩ := hA X hX H d hpos hd
  have hs : WeakSeedPool H (A*d) (A*d) := by
    refine ⟨pool,?_⟩
    intro S hS
    obtain ⟨K,hK,hKr,hlaw⟩ := hcover S hS
    exact ⟨K,hK,hKr,(trace_system_card hpool K).trans (Nat.pow_le_pow_right (by decide) hKr),
      weakOn_of_law hlaw⟩
  have hc := compressible_of_weak_pool hs
  apply compressible_mono hc
  calc
    15*(A*d+8*(A*d))+3 ≤ 135*(A*d)+3*d := by omega
    _ = (135*A+3)*d := by ring

theorem selectable_of_fixed_trace (h : FiniteWeakTraceConstruction.{u}) :
    FiniteSelectableWeakTrace.{u} := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,fun X hX H d hpos hd => ⟨tracePool H,tracePool_is_system H,hA X hX H d hpos hd⟩⟩

#print axioms trace_system_card
#print axioms tracePool_is_system
#print axioms linear_of_finite_selectable_trace
#print axioms selectable_of_fixed_trace

/-- With completely unrestricted candidate pools the weak formulation is
logically equivalent to linear compression, not a free solution. The trace
selector restriction above is the extra concrete structure worth studying. -/
def FiniteUniformWeakPool : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → WeakSeedPool H (A*d) (A*d)

theorem finite_weak_pool_of_linear (h : LinearSampleCompression.{u}) :
    FiniteUniformWeakPool.{u} := by
  classical
  obtain ⟨A,hA⟩ := h
  refine ⟨A,?_⟩
  intro X hX H d hpos hd
  obtain ⟨enc,dec,hok⟩ := hA X H d hd
  refine ⟨fun K => {dec K},?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨enc S,hsub,hcard,by rw [Finset.card_singleton]; exact Nat.pow_pos (by decide),?_⟩
  intro T hTS
  refine ⟨dec (enc S),Finset.mem_singleton_self _,?_⟩
  have he : correctPoints (dec (enc S)) T = T := by
    unfold correctPoints
    exact Finset.filter_eq_self.mpr fun p hp => hfit p.1 p.2 (hTS hp)
  rw [he]
  omega

theorem linear_of_finite_weak_pool (h : FiniteUniformWeakPool.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := h
  apply SampleCompression.Compactness.linear_iff_finite.mpr
  refine ⟨135*A+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa using compress_zero hd
  have hc := compressible_of_weak_pool (hA X hX H d (Nat.pos_of_ne_zero hz) hd)
  apply compressible_mono hc
  calc
    15*(A*d+8*(A*d))+3 ≤ 135*(A*d)+3*d := by omega
    _ = (135*A+3)*d := by ring

theorem finite_weak_pool_iff_linear :
    FiniteUniformWeakPool.{u} ↔ LinearSampleCompression.{u} :=
  ⟨linear_of_finite_weak_pool,finite_weak_pool_of_linear⟩

#print axioms finite_weak_pool_iff_linear

end SampleCompression.SeedResearch

