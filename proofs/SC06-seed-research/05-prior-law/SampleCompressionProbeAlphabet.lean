import SampleCompressionProbeBudget

/-! Counting small labeled subkeys of an unordered union. -/
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
variable {I X Y : Type} {E : X → Finset I} {q r m n : ℕ}

lemma chunk (hm : 0 < m) : (2*m+1)^m ≤ 2*(2*m)^m := by
  have step (j : ℕ) (hj : j ≤ m) :
      (2*m+1)^j * (2*m-j) ≤ (2*m)^j * (2*m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : (2*m+1)*(2*m-(j+1)) ≤ (2*m-j)*(2*m) := by
        have h : 2*m-j = 2*m-(j+1)+1 := by omega
        rw [h]
        nlinarith [show 2*m-(j+1) ≤ 2*m by omega]
      rw [pow_succ,pow_succ,mul_assoc ((2*m+1)^j)]
      exact (Nat.mul_le_mul_left _ he).trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (ih (by omega)))
  have h := step m le_rfl
  rw [show 2*m-m = m by omega] at h
  exact Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h) hm

lemma chunks (hm : 0 < m) (n : ℕ) :
    (2*m+1)^n ≤ 2^(n/m+1) * (2*m)^n := by
  let j := n/m+1
  have hnm : n ≤ m*j := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)).le
  have h : (2*m+1)^(m*j) ≤ 2^j*(2*m)^(m*j) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (chunk hm) _
  apply Nat.le_of_mul_le_mul_right (c := (2*m)^(m*j-n)) _ (by positivity)
  rw [mul_assoc (2^(n/m+1)),← pow_add,Nat.add_sub_of_le hnm]
  apply le_trans _ h
  exact (Nat.mul_le_mul_left ((2*m+1)^n)
    (Nat.pow_le_pow_left (Nat.le_succ (2*m)) (m*j-n))).trans_eq
      (by rw [← pow_add,Nat.add_sub_of_le hnm])

lemma small_count (S : Finset Y) (A : Finset (Finset Y))
    (ha : ∀ T ∈ A, T ⊆ S ∧ T.card ≤ r) (hm : 0 < m) :
    A.card ≤ (2*m)^r * 2^(S.card/m+1) := by
  have sub : A ⊆ S.powerset := fun t ht => Finset.mem_powerset.mpr (ha t ht).1
  have sum : ∑ T ∈ S.powerset, (2*m)^(S.card-T.card) = (2*m+1)^S.card := by
    have h := Finset.prod_add (fun _ : Y => (1:ℕ)) (fun _ => 2*m) S
    simp only [Finset.prod_const,one_pow,one_mul] at h
    rw [add_comm (2*m),h]
    apply Finset.sum_congr rfl
    intro T ht
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)]
  apply Nat.le_of_mul_le_mul_right (c := (2*m)^S.card) _ (by positivity)
  calc
    _ = ∑ _T ∈ A, (2*m)^S.card := by simp
    _ ≤ ∑ T ∈ A, (2*m)^r*(2*m)^(S.card-T.card) := by
      apply Finset.sum_le_sum
      intro T ht
      rw [← pow_add]
      have := (ha T ht).2
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ ∑ T ∈ S.powerset, (2*m)^r*(2*m)^(S.card-T.card) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum,mul_assoc]
      exact Nat.mul_le_mul_left _ (chunks hm S.card)

lemma small_rate {S : Finset Y} {A : Finset (Finset Y)}
    (ha : ∀ T ∈ A, T ⊆ S ∧ T.card ≤ r) (hs : S.card = n*2)
    {a : ℕ} (hle : a ≤ A.card) (hm : 0 < m) :
    (Nat.clog 2 a : ℚ) ≤ (2*width m+1)*r+1+2*((n:ℚ)/(m:ℚ)^2) := by
  have b : Nat.clog 2 a ≤ (2*width m+1)*r+1 + (n*2)/(m^2) := by
    apply Nat.clog_le_of_le_pow
    apply hle.trans
    apply (small_count S A ha (show 0 < m^2 by positivity)).trans
    rw [hs,add_assoc ((2*width m+1)*r),add_comm 1,pow_add 2 ((2*width m+1)*r),
      pow_mul 2 (2*width m+1) r]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_left
    rw [pow_succ 2 (2*width m),mul_comm 2 (width m),pow_mul 2 (width m) 2,mul_comm 2 (m^2)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (width_le m) _)
  have b' : (Nat.clog 2 a : ℚ) ≤ (2*width m+1)*r+1 + (((n*2)/(m^2):ℕ):ℚ) :=
    by exact_mod_cast b
  apply b'.trans
  apply add_le_add_right
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm (2:ℚ)]
  exact_mod_cast Nat.div_mul_le_self (n*2) (m^2)

#print axioms small_rate

end SampleCompression.SeedResearch.Probe
