import SampleCompressionSupportPartition

/-! A matching VC estimate needs only the local VC bounds.
No compression hypothesis is used for this direction. -/
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I : Type} {r d : ℕ} {E : X → Finset I}

lemma growth_vc {H : Set (X → Bool)} (h : VCAtMost H r) (T : Finset X)
    {m : ℚ} (hm : 1 ≤ m) :
    ((patterns T H).card:ℚ) ≤ m^r * (m⁻¹+1)^T.card := by
  let A := (patterns T H).shatterer
  have hp : 0 < m := by linarith
  have sub : A ⊆ T.powerset :=
    fun _ hu => Finset.mem_powerset.mpr (shatter_patterns hu).1
  have eq : ∑ U ∈ T.powerset, (m⁻¹)^U.card = (m⁻¹+1)^T.card := by
    simpa only [Finset.prod_const,one_pow,mul_one] using
      (Finset.prod_add (fun _ : X => m⁻¹) (fun _ => 1) T).symm
  calc
    _ ≤ (A.card:ℚ) := by exact_mod_cast (patterns T H).card_le_card_shatterer
    _ = ∑ _U ∈ A, (1:ℚ) := by simp
    _ ≤ ∑ U ∈ A, m^r * (m⁻¹)^U.card := by
      apply Finset.sum_le_sum
      intro U hu
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ hm (h _ (shatter_patterns hu).2)
    _ ≤ ∑ U ∈ T.powerset, m^r * (m⁻¹)^U.card :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = _ := by rw [← Finset.mul_sum,eq]

lemma small_sum {a : I → ℚ} (ha : ∀ i, 0 ≤ a i) (V : Finset I) :
    (∏ i ∈ V, (a i+1)) * (1 - ∑ i ∈ V, a i) ≤ 1 := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert j V hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,mul_comm (a j+1),mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left
    · nlinarith [sq_nonneg (a j),mul_nonneg (ha j) (Finset.sum_nonneg (s := V) (fun i _ => ha i))]
    exact Finset.prod_nonneg (fun i _ => by linarith [ha i])

variable {w : I → ℚ}

lemma cheap_factor (hw : ∀ i, 1 ≤ w i) {V : Finset I} (hv : cost w V < 1/2) :
    ∏ i ∈ V, ((w i ^ 2)⁻¹+1) ≤ 4/3 := by
  have hp (i) : 0 < w i := by linarith [hw i]
  have hn (i) : 0 ≤ (w i)⁻¹ := inv_nonneg.mpr (hp i).le
  have he : ∑ i ∈ V, (w i ^ 2)⁻¹ ≤ 1/4 := by
    calc
      _ ≤ ∑ i ∈ V, (w i)⁻¹ * (1/2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hh : (w i)⁻¹ ≤ 1/2 := (Finset.single_le_sum (fun j _ => hn j) hi).trans hv.le
        rw [← inv_pow,pow_two]
        exact mul_le_mul_of_nonneg_left hh (hn i)
      _ = cost w V * (1/2) := by rw [← Finset.sum_mul,cost]
      _ ≤ _ := by linarith
  have lim := small_sum (a := fun i => (w i ^ 2)⁻¹) (by intro i; positivity) V
  have np : 0 ≤ ∏ i ∈ V, ((w i ^ 2)⁻¹+1) := Finset.prod_nonneg (fun i _ => by positivity)
  linarith [mul_le_mul_of_nonneg_left he np]

variable [Fintype I]

lemma cheap_product {T : Finset X} (hw : ∀ i, 1 ≤ w i)
    (hx : ∀ x ∈ T, cost w (E x) < 1/2) :
    ∏ i, ((w i ^ 2)⁻¹+1)^(fiber E T i).card ≤ (4/3:ℚ)^T.card := by
  let a (i : I) := (w i ^ 2)⁻¹+1
  have eq (i) : (a i)^(fiber E T i).card = ∏ x ∈ T, if i ∈ E x then a i else 1 := by
    rw [← Finset.prod_filter,Finset.prod_const]
    rfl
  change ∏ i, (a i)^(fiber E T i).card ≤ _
  simp_rw [eq]
  rw [Finset.prod_comm,← Finset.prod_const]
  simp only [Finset.prod_ite_mem,Finset.univ_inter]
  apply prod_mono
  · exact fun _ _ => Finset.prod_nonneg (fun _ _ => by unfold a; positivity)
  exact fun x hx' => cheap_factor hw (hx x hx')

theorem copies_upper {G : I → Set (X → Bool)} (hd : CopiesBound E r d) (hr : 0 < r)
    (hv : ∀ i, VCAtMost (G i) r) (f : Table X I) : VCAtMost (Model E f G) (8*d) := by
  obtain ⟨F,w,hf,hw,hp,hx⟩ := prices hd hr
  intro S hs
  let T := S \ F
  have good (x) (h : x ∈ T) : cost w (E x) < 1/2 := hx x (Finset.mem_sdiff.mp h).2
  have pr : ∏ i, (w i ^ 2)^r ≤ (16:ℚ)^d := by
    rw [Finset.prod_pow,Finset.prod_pow,← pow_mul,mul_comm 2 r,pow_mul]
    apply le_trans (pow_le_pow_left₀ (pow_nonneg (Finset.prod_nonneg
      (fun i _ => by linarith [hw i])) r) hp 2)
    rw [← pow_mul,mul_comm d 2,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have lim : (2:ℚ)^T.card ≤ 16^d * (4/3:ℚ)^T.card := by
    apply (shattered_count hs (show T ⊆ S from Finset.sdiff_subset)).trans
    apply le_trans (prod_mono (fun _ _ => by positivity)
      (fun i _ => growth_vc (hv i) _ (show 1 ≤ w i ^ 2 by nlinarith [hw i])))
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul pr (cheap_product hw good)
      (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
  have he : (3/2:ℚ)^T.card ≤ (3/2:ℚ)^(7*d) := by
    rw [show (3/2:ℚ) = 2/(4/3) by norm_num,div_pow,div_le_iff₀ (by positivity),pow_mul]
    exact lim.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
  have le := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<3/2)).mp he
  have sub := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := F))
  have eq : T.card + (S ∩ F).card = S.card := Finset.card_sdiff_add_card_inter S F
  omega

#print axioms growth_vc
#print axioms copies_upper

end SampleCompression.SeedResearch.Support
