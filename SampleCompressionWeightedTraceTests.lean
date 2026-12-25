import SampleCompressionDualFrequency

/-! SC06-E: a bounded adversarial certificate for failure of a pointwise
weak law, via multiplicative weights. Repeated test points are allowed,
but the witness length is O(log |C|). This does not use real-valued minimax. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

noncomputable def listCorrect (g : X → Bool) (L : List (X × Bool)) : ℕ :=
  by classical exact (L.filter (fun p => g p.1 = p.2)).length

noncomputable def listWeight (g : X → Bool) (L : List (X × Bool)) : ℕ :=
  2^(listCorrect g L)

noncomputable def listTotal (C : Finset (X → Bool)) (L : List (X × Bool)) : ℕ :=
  ∑ g ∈ C, listWeight g L

lemma listWeight_cons (g : X → Bool) (L : List (X × Bool)) (p : X × Bool) :
    listWeight g (p::L) = listWeight g L +
      (if g p.1 = p.2 then listWeight g L else 0) := by
  classical
  by_cases h : g p.1 = p.2
  · have he : listCorrect g (p::L) = listCorrect g L+1 := by
      simp [listCorrect,h]
    rw [listWeight,he,Nat.pow_succ,ite_eq_left h,listWeight]
    omega
  · have he : listCorrect g (p::L) = listCorrect g L := by
      simp [listCorrect,h]
    simp [listWeight,he,h]

lemma listTotal_cons (C : Finset (X → Bool)) (L : List (X × Bool)) (p : X × Bool) :
    listTotal C (p::L) = listTotal C L +
      ∑ g ∈ C.filter (fun g => g p.1 = p.2), listWeight g L := by
  classical
  unfold listTotal
  simp only [listWeight_cons,Finset.sum_add_distrib,Finset.sum_filter]

lemma listTotal_pos {C : Finset (X → Bool)} (hC : C.Nonempty) (L : List (X×Bool)) :
    0 < listTotal C L := by
  classical
  obtain ⟨g,hg⟩ := hC
  have hp : 0 < listWeight g L := Nat.pow_pos (by decide)
  have hle : listWeight g L ≤ listTotal C L :=
    Finset.single_le_sum (f := fun g => listWeight g L) (fun _ _ => Nat.zero_le _) hg
  exact hp.trans_le hle

/-- Integer arithmetic for the dual mistake process. The numerical slack is
2^46 > 2·7^16. -/
lemma dual_weight_budget {n c M W : ℕ} (hc : 7*n ≤ 8*c)
    (hw : 2^c ≤ W) (hW : 4^n*W ≤ 7^n*M) : 2^n ≤ M^16 := by
  have h1 : 2^(2*n+c) ≤ 7^n*M := by
    rw [Nat.pow_add,Nat.pow_mul]
    exact (Nat.mul_le_mul_left _ hw).trans hW
  have h2 := Nat.pow_le_pow_left h1 8
  have h3 : 2^(23*n) ≤ (7^8)^n*M^8 := by
    calc
      2^(23*n) ≤ 2^((2*n+c)*8) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(2*n+c))^8 := by rw [Nat.pow_mul]
      _ ≤ (7^n*M)^8 := h2
      _ = (7^8)^n*M^8 := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm n 8,Nat.pow_mul]
  have h4 := Nat.pow_le_pow_left h3 2
  have h5 : (2*(7^8)^2)^n ≤ ((2^23)^2)^n :=
    Nat.pow_le_pow_left (by norm_num) _
  have h6 : 2^n * (7^8)^(n*2) ≤ (7^8)^(n*2)*M^16 := by
    calc
      2^n * (7^8)^(n*2) = (2*(7^8)^2)^n := by rw [Nat.mul_pow,← Nat.pow_mul (7^8) 2 n,Nat.mul_comm 2 n]
      _ ≤ ((2^23)^2)^n := h5
      _ = (2^(23*n))^2 := by
        rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
        congr 1
        omega
      _ ≤ ((7^8)^n*M^8)^2 := h4
      _ = (7^8)^(n*2)*M^16 := by rw [Nat.mul_pow,← Nat.pow_mul (7^8) n 2,← Nat.pow_mul M 8 2]
  rw [Nat.mul_comm (2^n)] at h6
  exact Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos (by decide))

/-- When no law satisfies the pointwise 3/4 agreement requirement, there
exists a multiset test of length 16(t+1) on which every candidate fails
the stronger 7/8 agreement requirement. -/
theorem weakLaw_failure_short_list {C : Finset (X → Bool)} {S : Sample X} {t : ℕ}
    (hC : C.Nonempty) (hc : C.card ≤ 2^t) (hn : ¬ WeakLaw C S) :
    ∃ L : List (X×Bool), L.length = 16*(t+1) ∧ (∀ p ∈ L, p ∈ S) ∧
      ∀ g ∈ C, 8*listCorrect g L < 7*L.length := by
  classical
  have step (L : List (X×Bool)) : ∃ p ∈ S, 4*listTotal C (p::L) ≤ 7*listTotal C L := by
    have hbad : ∃ p ∈ S, 4*(∑ g ∈ C.filter (fun g => g p.1 = p.2), listWeight g L) <
        3*listTotal C L := by
      by_contra h
      push Not at h
      exact hn ⟨fun g => listWeight g L,listTotal_pos hC L, h⟩
    obtain ⟨p,hp,hb⟩ := hbad
    refine ⟨p,hp,?_⟩
    rw [listTotal_cons]
    omega
  have build (n : ℕ) : ∃ L : List (X×Bool), L.length = n ∧ (∀ p ∈ L, p ∈ S) ∧
      4^n*listTotal C L ≤ 7^n*C.card := by
    induction n with
    | zero => exact ⟨[],rfl,by simp,by simp [listTotal,listWeight,listCorrect]⟩
    | succ n ih =>
      obtain ⟨L,hL,hLS,hW⟩ := ih
      obtain ⟨p,hp,hstep⟩ := step L
      refine ⟨p::L,by simp [hL],?_ ,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hp
        · exact hLS z hz
      · calc
          4^(n+1)*listTotal C (p::L) = 4^n*(4*listTotal C (p::L)) := by rw [Nat.pow_succ,Nat.mul_assoc]
          _ ≤ 4^n*(7*listTotal C L) := Nat.mul_le_mul_left _ hstep
          _ = 7*(4^n*listTotal C L) := by ring
          _ ≤ 7*(7^n*C.card) := Nat.mul_le_mul_left _ hW
          _ = 7^(n+1)*C.card := by rw [Nat.pow_succ]; ring
  let n := 16*(t+1)
  obtain ⟨L,hL,hLS,hW⟩ := build n
  refine ⟨L,hL,hLS,?_⟩
  intro g hg
  by_contra hh
  have hgc : 7*n ≤ 8*listCorrect g L := by omega
  have hw : 2^(listCorrect g L) ≤ listTotal C L :=
    Finset.single_le_sum (f := fun g => listWeight g L) (fun _ _ => Nat.zero_le _) hg
  have hb := dual_weight_budget hgc hw hW
  have hpow : 2^n ≤ 2^(16*t) := calc
    _ ≤ C.card^16 := hb
    _ ≤ (2^t)^16 := Nat.pow_le_pow_left hc 16
    _ = _ := by rw [← Nat.pow_mul,Nat.mul_comm t 16]
  have hlen := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  dsimp [n] at hlen
  omega

theorem weakLaw_of_bounded_weighted_tests {C : Finset (X → Bool)} {S : Sample X} {t : ℕ}
    (hc : C.card ≤ 2^t)
    (h : ∀ L : List (X×Bool), L.length ≤ 16*(t+1) → (∀ p ∈ L, p ∈ S) →
      ∃ g ∈ C, 7*L.length ≤ 8*listCorrect g L) :
    WeakLaw C S := by
  classical
  have hC : C.Nonempty := by
    obtain ⟨g,hg,_⟩ := h [] (by simp) (by simp)
    exact ⟨g,hg⟩
  by_contra hn
  obtain ⟨L,hL,hLS,hbad⟩ := weakLaw_failure_short_list hC hc hn
  obtain ⟨g,hg,hgc⟩ := h L hL.le hLS
  exact (not_lt_of_ge hgc) (hbad g hg)

/-- A concrete bounded-size adversarial test formulation of the remaining
finite trace construction. This sufficient condition is not claimed solved. -/
def FiniteWeightedTraceTests : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d →
      ∃ pool : Sample X → Finset (X → Bool), IsTraceSystem H pool ∧
        ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ A*d ∧
          ∀ L : List (X×Bool), L.length ≤ 16*(A*d+1) → (∀ p ∈ L, p ∈ S) →
            ∃ g ∈ pool K, 7*L.length ≤ 8*listCorrect g L

theorem selectable_trace_of_weighted_tests (h : FiniteWeightedTraceTests.{u}) :
    FiniteSelectableWeakTrace.{u} := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A,?_⟩
  intro X hX H d hpos hd
  obtain ⟨pool,hpool,hcover⟩ := hA X hX H d hpos hd
  refine ⟨pool,hpool,?_⟩
  intro S hS
  obtain ⟨K,hK,hKc,htest⟩ := hcover S hS
  have hc := (trace_system_card hpool K).trans (Nat.pow_le_pow_right (by decide) hKc)
  exact ⟨K,hK,hKc,weakLaw_of_bounded_weighted_tests hc htest⟩

theorem linear_of_weighted_trace_tests (h : FiniteWeightedTraceTests.{u}) :
    LinearSampleCompression.{u} :=
  linear_of_finite_selectable_trace (selectable_trace_of_weighted_tests h)

#print axioms dual_weight_budget
#print axioms weakLaw_failure_short_list
#print axioms weakLaw_of_bounded_weighted_tests
#print axioms linear_of_weighted_trace_tests
end SampleCompression.SeedResearch

