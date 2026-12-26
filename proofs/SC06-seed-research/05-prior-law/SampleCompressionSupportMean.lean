import SampleCompressionSupportCompression

/-! Finite rational averages used in the support lower bound. -/
namespace SampleCompression.SeedResearch.Support
open scoped Classical
variable {A B : Type}

noncomputable def bit (p : Prop) : ℚ := if p then 1 else 0

lemma bit_pos (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

@[simp] lemma bit_true : bit True = 1 := by simp [bit]
@[simp] lemma bit_false : bit False = 0 := by simp [bit]

lemma bit_or {p q : Prop} : bit (p ∨ q) ≤ bit p + bit q := by
  unfold bit
  by_cases hp : p <;> by_cases hq : q <;> norm_num [hp,hq]

lemma bit_prod (s : Finset A) (p : A → Prop) :
    (∏ i ∈ s, bit (p i)) = bit (∀ i ∈ s, p i) := by
  by_cases h : ∀ i ∈ s, p i
  · simp only [bit,ite_eq_left h]
    exact Finset.prod_eq_one (fun i hi => ite_eq_left (h i hi))
  rw [show bit (∀ i ∈ s, p i) = 0 from ite_eq_right h]
  push Not at h
  obtain ⟨i,hi,hp⟩ := h
  exact Finset.prod_eq_zero hi (ite_eq_right hp)

noncomputable def avg [Fintype A] (f : A → ℚ) := (∑ a, f a) / (Fintype.card A : ℚ)

variable [Fintype A]

lemma avg_congr {f g : A → ℚ} (h : ∀ a, f a = g a) : avg f = avg g :=
  congrArg avg (funext h)

lemma avg_le {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

lemma avg_nonneg {f : A → ℚ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg (fun i _ => h i)) (by positivity)

lemma avg_const [Nonempty A] (c : ℚ) : avg (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℚ) ≠ 0 := by positivity
  simp [avg,mul_comm, h]

lemma avg_bound [Nonempty A] {f : A → ℚ} {c : ℚ} (h : ∀ a, f a ≤ c) : avg f ≤ c :=
  (avg_le (g := fun _ => c) h).trans_eq (avg_const c)

lemma avg_equiv (e : A ≃ A) (f : A → ℚ) : avg (fun a => f (e a)) = avg f := by
  rw [avg,avg,Equiv.sum_comp]

lemma avg_add (f g : A → ℚ) : avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

lemma avg_mul (c : ℚ) (f : A → ℚ) : avg (fun a => c * f a) = c*avg f := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

lemma avg_sum (s : Finset B) (f : A → B → ℚ) :
    avg (fun a => ∑ b ∈ s, f a b) = ∑ b ∈ s, avg (fun a => f a b) := by
  simp only [avg,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]

lemma avg_swap [Fintype B] (f : A → B → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm,mul_right_comm]

lemma avg_pi [Fintype B] (f : A → B → ℚ) :
    avg (fun v : A → B => ∏ i, f i (v i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_fun,Finset.prod_div_distrib,Fintype.prod_sum,Finset.prod_const,
    Finset.card_univ,Nat.cast_pow]

lemma avg_pi_sub [Fintype B] [Nonempty B] (s : Finset A) (f : A → B → ℚ) :
    avg (fun v : A → B => ∏ i ∈ s, f i (v i)) = ∏ i ∈ s, avg (f i) := by
  let g (i : A) (b : B) := if i ∈ s then f i b else 1
  have h (i) : avg (g i) = if i ∈ s then avg (f i) else 1 := by
    by_cases hi : i ∈ s
    · simp only [g,ite_eq_left hi]
    simp only [g,ite_eq_right hi,avg_const]
  have he := avg_pi g
  simp_rw [h] at he
  simpa only [g,Finset.prod_ite_mem,Finset.univ_inter] using he

lemma avg_exists [Nonempty A] (f : A → ℚ) : ∃ a, f a ≤ avg f := by
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨a,(avg_const (A := A) (f a)).symm.le.trans
    (avg_le (fun b => h b (Finset.mem_univ _)))⟩

#print axioms avg_pi_sub

end SampleCompression.SeedResearch.Support
