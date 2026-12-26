import SampleCompressionLinearLower
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SetFamily.Shatter

/-! A factorial number of traces on m(log m + 1) probes pays for
the cost of indexing all m coordinates. The estimates use integers. -/
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
variable {I X : Type} {q : ℕ}

def width (m : ℕ) := Nat.log 2 m + 1

theorem width_le (m : ℕ) : m ≤ 2 ^ width m :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le

lemma factorial_sq (m : ℕ) : m^m ≤ m.factorial ^ 2 := by
  have h := Finset.prod_range_reflect (fun i : ℕ => i+1) m
  rw [Finset.prod_range_add_one_eq_factorial] at h
  have e := congrArg (fun a => m.factorial * a) h
  change m.factorial * _ = _ at e
  rw [pow_two,← e,Nat.factorial_eq_prod_range_add_one,← Finset.prod_mul_distrib]
  calc
    m^m = ∏ _i ∈ Finset.range m, m := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have e : i+(m-1-i)+1 = m := by omega
      nlinarith [Nat.zero_le (i*(m-1-i))]

lemma weighted (T : Finset X) (A : Finset (Finset X))
    (hsub : ∀ S ∈ A, S ⊆ T) {d : ℕ} (hd : ∀ S ∈ A.shatterer, S.card ≤ d) :
    A.card * 4^T.card ≤ 5^T.card * 4^d := by
  have sub : A.shatterer ⊆ T.powerset := by
    intro S hs
    obtain ⟨U,hu,h⟩ := (Finset.mem_shatterer.mp hs).exists_superset
    exact Finset.mem_powerset.mpr (h.trans (hsub U hu))
  calc
    _ ≤ A.shatterer.card * 4^T.card := Nat.mul_le_mul_right _ A.card_le_card_shatterer
    _ = ∑ _S ∈ A.shatterer, 4^T.card := by simp
    _ ≤ ∑ S ∈ A.shatterer, 4^(T.card-S.card) * 4^d := by
      apply Finset.sum_le_sum
      intro S hs
      rw [← pow_add]
      have := hd S hs
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ S ∈ T.powerset, 4^(T.card-S.card) * 4^d :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = _ := by rw [← Finset.sum_mul,weighted_powerset_sum]

lemma cost_arith {m N d : ℕ} (hl : N ≤ m * width m)
    (hc : m.factorial * 4^N ≤ 5^N * 4^d) : m * width m ≤ 3*m+12*d := by
  let M := m * width m
  have h : m.factorial * 4^M ≤ 5^M * 4^d := by
    have hw := Nat.mul_le_mul hc (Nat.pow_le_pow_left (by decide : 4 ≤ 5) (M-N))
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hl,mul_right_comm (5^N),← pow_add,
      Nat.add_sub_of_le hl] at hw
    exact hw
  have low : 2^M ≤ m.factorial^2 * 2^m := by
    by_cases hm : m = 0
    · simp [M,hm]
    unfold M width
    rw [mul_comm m, pow_mul, pow_succ, mul_pow]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_log_le_self _ hm) m).trans
      (factorial_sq m))
  have big : 32^M ≤ 25^M * 2^(m+4*d) := by
    calc
      _ = 2^M * (4^M)^2 := by rw [← pow_mul,mul_comm M 2, pow_mul 4 2 M,← mul_pow]; rfl
      _ ≤ (m.factorial^2 * 2^m) * (4^M)^2 := Nat.mul_le_mul_right _ low
      _ = (m.factorial * 4^M)^2 * 2^m := by ring
      _ ≤ (5^M * 4^d)^2 * 2^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
      _ = _ := by
        have swap (x n : ℕ) : (x^n)^2 = (x^2)^n := by rw [← pow_mul,← pow_mul,mul_comm]
        rw [mul_pow,swap 5 M,swap 4 d,pow_add 2 m,pow_mul 2 4 d]
        rw [mul_assoc,mul_comm ((4^2)^d)]
        rfl
  by_contra! hn
  have pos : 0 < M := by unfold M; omega
  have hle : (m+4*d)*3 ≤ M := by unfold M; omega
  have bad : (32^3)^M ≤ (25^3*2)^M := by
    calc
      _ = (32^M)^3 := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ (25^M * 2^(m+4*d))^3 := Nat.pow_le_pow_left big _
      _ = (25^3)^M * 2^((m+4*d)*3) := by
        rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm M 3]
      _ ≤ (25^3)^M * 2^M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
      _ = _ := by rw [mul_pow]
  exact (Nat.pow_lt_pow_left (by decide : 25^3*2 < 32^3) pos.ne').not_ge bad

theorem large_trace {T : Finset X} {A : Finset (Finset X)} {m : ℕ}
    (hsub : ∀ S ∈ A, S ⊆ T) (ht : T.card ≤ m * width m) (ha : m.factorial ≤ A.card) :
    ∃ S, A.Shatters S ∧ m * width m ≤ 3*m+12*S.card := by
  have hp := (Nat.factorial_pos m).trans_le ha
  have hn : A.shatterer.Nonempty :=
    Finset.card_pos.mp (hp.trans_le A.card_le_card_shatterer)
  obtain ⟨S,hs,hm⟩ := Finset.exists_max_image _ Finset.card hn
  exact ⟨S,Finset.mem_shatterer.mp hs,cost_arith ht
    ((Nat.mul_le_mul_right _ ha).trans (weighted T A hsub hm))⟩

#print axioms large_trace

end SampleCompression.SeedResearch.Probe
