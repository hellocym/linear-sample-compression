import SampleCompressionWeakPool

/-! SC06-E: a bounded local-test criterion for weak candidate pools.
If a 2^t-element pool contains a consistent row on every subsample of at
most 4(t+1) points, it contains a 3/4-correct row on every subsample
(regardless of its size). This localizes the remaining construction. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u}

lemma quarter_cut (C : Finset (X → Bool)) (T : Sample X)
    (hC : C.Nonempty)
    (hbad : ∀ g ∈ C, 4*(correctPoints g T).card < 3*T.card) :
    ∃ p ∈ T, 4*(C.filter (fun g => g p.1 = p.2)).card ≤ 3*C.card := by
  classical
  have hsum : (∑ p ∈ T, (C.filter (fun g => g p.1 = p.2)).card) =
      ∑ g ∈ C, (correctPoints g T).card := by
    calc
      _ = ∑ p ∈ T, ∑ g ∈ C, if g p.1 = p.2 then 1 else 0 := by
        simp
      _ = ∑ g ∈ C, ∑ p ∈ T, if g p.1 = p.2 then 1 else 0 := Finset.sum_comm
      _ = _ := by simp [correctPoints]
  by_contra hn
  push Not at hn
  have hlo : 3*T.card*C.card ≤ 4*(∑ g ∈ C, (correctPoints g T).card) := by
    calc
      _ = ∑ _p ∈ T, 3*C.card := by simp [Nat.mul_assoc,Nat.mul_left_comm]
      _ ≤ ∑ p ∈ T, 4*(C.filter (fun g => g p.1 = p.2)).card :=
        Finset.sum_le_sum fun p hp => Nat.le_of_lt (hn p hp)
      _ = _ := by rw [← Finset.mul_sum,hsum]
  have hhi : 4*(∑ g ∈ C, (correctPoints g T).card)+C.card ≤ 3*T.card*C.card := by
    calc
      _ = ∑ g ∈ C, (4*(correctPoints g T).card+1) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        simp
      _ ≤ ∑ _g ∈ C, 3*T.card := Finset.sum_le_sum fun g hg => by have hh := hbad g hg; omega
      _ = _ := by simp [Nat.mul_comm]
  have hp := Finset.card_pos.mpr hC
  omega

lemma bad_local_witness (C : Finset (X → Bool)) (T : Sample X) (t : ℕ)
    (hC : C.card ≤ 2^t)
    (hbad : ∀ g ∈ C, 4*(correctPoints g T).card < 3*T.card) :
    ∃ U : Sample X, U ⊆ T ∧ U.card ≤ 4*(t+1) ∧ versions C U = ∅ := by
  classical
  have build : ∀ j : ℕ, ∃ U : Sample X, U ⊆ T ∧ U.card ≤ j ∧
      4^j*(versions C U).card ≤ 3^j*C.card := by
    intro j
    induction j with
    | zero => exact ⟨∅,Finset.empty_subset _,by simp,by simp [versions_empty]⟩
    | succ j ih =>
      obtain ⟨U,hU,hcard,hbound⟩ := ih
      by_cases hzero : (versions C U).Nonempty
      · have hb : ∀ g ∈ versions C U, 4*(correctPoints g T).card < 3*T.card := by
          intro g hg
          exact hbad g (Finset.mem_filter.mp hg).1
        obtain ⟨p,hp,hcut⟩ := quarter_cut (versions C U) T hzero hb
        let V := insert p U
        have hv : versions C V = (versions C U).filter (fun g => g p.1 = p.2) := by
          cases p
          exact versions_insert C U _ _
        refine ⟨V,Finset.insert_subset_iff.mpr ⟨hp,hU⟩,(Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1),?_⟩
        have hcut' : 4*(versions C V).card ≤ 3*(versions C U).card := by simpa only [hv] using hcut
        calc
          4^(j+1)*(versions C V).card = 4^j*(4*(versions C V).card) := by rw [Nat.pow_succ,Nat.mul_assoc]
          _ ≤ 4^j*(3*(versions C U).card) := Nat.mul_le_mul_left _ hcut'
          _ = 3*(4^j*(versions C U).card) := by ring
          _ ≤ 3*(3^j*C.card) := Nat.mul_le_mul_left _ hbound
          _ = 3^(j+1)*C.card := by rw [Nat.pow_succ]; ring
      · have hz : versions C U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hzero
        exact ⟨U,hU,hcard.trans (by omega),by simp [hz]⟩
  let j := 4*(t+1)
  obtain ⟨U,hU,hcard,hbound⟩ := build j
  refine ⟨U,hU,hcard,?_⟩
  by_contra hz
  have hpos : 1 ≤ (versions C U).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  have hle : 4^j ≤ 3^j*C.card := by
    have hl := Nat.mul_le_mul_left (4^j) hpos
    simpa using hl.trans hbound
  have hlt : 3^j*C.card < 4^j := calc
    _ ≤ 3^j*2^t := Nat.mul_le_mul_left _ hC
    _ ≤ 3^j*2^(t+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (81*2)^(t+1) := by dsimp [j]; rw [Nat.pow_mul,← Nat.mul_pow]
    _ < 256^(t+1) := by exact Nat.pow_lt_pow_left (by decide) (by omega)
    _ = 4^j := by dsimp [j]; rw [Nat.pow_mul]
  omega

/-- A local exact-fit test over O(log |C|) points suffices for weak coverage. -/
theorem weakOn_of_local_cover {C : Finset (X → Bool)} {S : Sample X} {t : ℕ}
    (hC : C.card ≤ 2^t)
    (h : ∀ U : Sample X, U ⊆ S → U.card ≤ 4*(t+1) → ∃ g ∈ C, Fits g U) :
    WeakOn C S := by
  classical
  intro T hT
  by_contra hn
  push Not at hn
  obtain ⟨U,hUT,hUc,hz⟩ := bad_local_witness C T t hC hn
  obtain ⟨g,hg,hfit⟩ := h U (hUT.trans hT) hUc
  have hm : g ∈ versions C U := Finset.mem_filter.mpr ⟨hg,hfit⟩
  rw [hz] at hm
  exact Finset.notMem_empty _ hm

/-- A second concrete finite-domain target: a fixed trace representative
pool selected by O(d) labeled examples need only cover tests of O(d) labels. -/
def FiniteLocalTraceConstruction : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → ∀ S, Realizable H S →
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ A*d ∧
        ∀ U : Sample X, U ⊆ S → U.card ≤ 4*(A*d+1) →
          ∃ g ∈ tracePool H K, Fits g U

theorem linear_of_finite_local_trace (h : FiniteLocalTraceConstruction.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := h
  apply SampleCompression.Compactness.linear_iff_finite.mpr
  refine ⟨135*A+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa using compress_zero hd
  have hpos : 0 < d := Nat.pos_of_ne_zero hz
  have hs : WeakSeedPool H (A*d) (A*d) := by
    refine ⟨tracePool H,?_⟩
    intro S hS
    obtain ⟨K,hK,hKr,hcover⟩ := hA X hX H d hpos hd S hS
    have hcard := (tracePool_card H K).trans (Nat.pow_le_pow_right (by decide) hKr)
    exact ⟨K,hK,hKr,hcard,weakOn_of_local_cover hcard hcover⟩
  have hc := compressible_of_weak_pool hs
  apply compressible_mono hc
  calc
    15*(A*d+8*(A*d))+3 ≤ 135*(A*d)+3*d := by omega
    _ = (135*A+3)*d := by ring

#print axioms quarter_cut
#print axioms bad_local_witness
#print axioms weakOn_of_local_cover
#print axioms linear_of_finite_local_trace
end SampleCompression.SeedResearch

