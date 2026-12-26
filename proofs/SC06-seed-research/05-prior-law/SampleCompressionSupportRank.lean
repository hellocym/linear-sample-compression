import SampleCompressionProbeCompression

/-! A parameter of the incidence relation alone. Saturating a small
exceptional set makes all remaining edges cheap under the same weights. -/
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {I X : Type} {E : X → Finset I} {S T : Finset X} {w : I → ℚ} {d : ℕ}

lemma prod_mono {s : Finset I} {a b : I → ℚ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj]
    have hp : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have he : ∀ i ∈ s, a i ≤ b i := fun i hi => hab i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hab _ (Finset.mem_insert_self _ _)) (ih hp he)
      (Finset.prod_nonneg hp)
      ((ha _ (Finset.mem_insert_self _ _)).trans (hab _ (Finset.mem_insert_self _ _)))

lemma product_est (a : I → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 1)
    (V : Finset I) :
    (1 + ∑ i ∈ V, a i) ≤ ∏ i ∈ V, (1+a i) ∧
    (1 - (∑ i ∈ V, a i)/2) ≤ ∏ i ∈ V, (1-a i/2) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have hp := Finset.sum_nonneg (s := V) (fun j _ => ha j)
    have h := mul_nonneg (ha i) hp
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 1+a i by linarith [ha i])]
    nlinarith [mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ 1-a i/2 by linarith [hb i])]

variable [Fintype I]

lemma growth (a : I → ℚ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    2 ≤ ∏ i, (1+a i) ∧ ∏ i, (1+a i) ≤ 4 := by
  have hb (i) : a i ≤ 1 := (Finset.single_le_sum (fun j _ => ha j)
    (Finset.mem_univ i)).trans_eq hs
  obtain ⟨h1,h2⟩ := product_est a ha hb Finset.univ
  rw [hs] at h1 h2
  refine ⟨by linarith,?_⟩
  have sub : ∏ i, ((1+a i)*(1-a i/2)^2) ≤ ∏ _i : I, (1:ℚ) := by
    apply prod_mono
    · exact fun i _ => mul_nonneg (by linarith [ha i]) (sq_nonneg _)
    intro i _
    nlinarith [mul_le_mul_of_nonneg_right (hb i) (sq_nonneg (a i))]
  rw [Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_const_one] at sub
  have bb : (1:ℚ)/4 ≤ (∏ i, (1-a i/2))^2 := by nlinarith
  have nn : 0 ≤ ∏ i, (1+a i) := by linarith
  linarith [mul_le_mul_of_nonneg_left bb nn]

noncomputable def volume (E : X → Finset I) (T : Finset X) (i : I) : ℚ :=
  1+2*(degree E T i : ℚ)

def Dense (E : X → Finset I) (S : Finset X) : Prop :=
  ∀ T ⊆ S, (2:ℚ)^T.card ≤ ∏ i, volume E T i

def Bound (E : X → Finset I) (d : ℕ) : Prop := ∀ S, Dense E S → S.card ≤ d

def Certificate (E : X → Finset I) (S : Finset X) (w : I → ℚ) : Prop :=
  (∀ i, 1 ≤ w i) ∧ (∏ i, w i) ≤ 4^S.card ∧
  ∀ T ⊆ S, (2:ℚ)^T.card ≤ ∏ i, min (w i) (volume E T i)

omit [Fintype I] in
lemma vol_one (E : X → Finset I) (T : Finset X) (i : I) : 1 ≤ volume E T i := by
  unfold volume
  simp

theorem Certificate.dense (h : Certificate E S w) : Dense E S := by
  intro T ht
  apply (h.2.2 T ht).trans
  exact prod_mono (fun i _ => le_min (by linarith [h.1 i]) (by linarith [vol_one E T i]))
    (fun _ _ => min_le_right _ _)

def cost (w : I → ℚ) (B : Finset I) := ∑ i ∈ B, (w i)⁻¹

omit [Fintype I] in
lemma vol_insert {x : X} (hx : x ∉ T) (E : X → Finset I) (i : I) :
    volume E (insert x T) i = volume E T i + if i ∈ E x then 2 else 0 := by
  unfold volume degree
  by_cases he : i ∈ E x
  · simp [Finset.filter_insert,he,hx]
    ring
  simp [Finset.filter_insert,he]

#print axioms growth
#print axioms Certificate.dense

lemma Certificate.extend (h : Certificate E S w) {x : X} (hx : x ∉ S)
    (he : 1/2 ≤ cost w (E x)) : ∃ z, Certificate E (insert x S) z := by
  let c := cost w (E x)
  have hc : 0 < c := by change (1:ℚ)/2 ≤ c at he; linarith
  have hp (i) : 0 < w i := by linarith [h.1 i]
  let u (i) := if i ∈ E x then (w i)⁻¹ / c else 0
  have hn (i) : 0 ≤ u i := by
    unfold u
    split
    · exact div_nonneg (inv_nonneg.mpr (hp i).le) hc.le
    exact le_rfl
  have norm : ∑ i, u i = 1 := by
    unfold u
    rw [Finset.sum_ite_mem,Finset.univ_inter]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hc.ne'
  obtain ⟨lo,up⟩ := growth u hn norm
  let z (i) := w i * (1+u i)
  have raised (i) : w i ≤ z i := by
    unfold z
    nlinarith [mul_nonneg (hp i).le (hn i)]
  refine ⟨z,fun i => (h.1 i).trans (raised i),?_,?_⟩
  · unfold z
    rw [Finset.prod_mul_distrib,Finset.card_insert_of_notMem hx,pow_succ]
    exact mul_le_mul h.2.1 up (by linarith) (by positivity)
  intro T ht
  have nn (A : Finset X) (i) : 0 ≤ min (w i) (volume E A i) :=
    le_min (hp i).le (by linarith [vol_one E A i])
  by_cases xt : x ∈ T
  · let B := T.erase x
    have bs : B ⊆ S := by
      intro y hy
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (ht mem)).resolve_left ne
    have eq : T = insert x B := (Finset.insert_erase xt).symm
    rw [eq,Finset.card_insert_of_notMem (show x ∉ B by simp [B]),pow_succ]
    apply (mul_le_mul (h.2.2 B bs) lo (by norm_num)
      (Finset.prod_nonneg (fun i _ => nn B i))).trans
    rw [← Finset.prod_mul_distrib]
    apply prod_mono
    · exact fun i _ => mul_nonneg (nn B i) (by linarith [hn i])
    intro i _
    refine le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [hn i])) ?_
    rw [vol_insert (show x ∉ B by simp [B]),mul_add,mul_one]
    apply add_le_add (min_le_right _ _)
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (hn i)).trans
    by_cases hi : i ∈ E x
    · simp only [u,ite_eq_left hi,← mul_div_assoc,mul_inv_cancel₀ (hp i).ne']
      apply (div_le_iff₀ hc).mpr
      change (1:ℚ)/2 ≤ c at he
      linarith
    simp [u,hi]
  have ts : T ⊆ S := fun y hy =>
    (Finset.mem_insert.mp (ht hy)).resolve_left (by rintro rfl; contradiction)
  apply (h.2.2 _ ts).trans
  exact prod_mono (fun i _ => nn T i) (fun i _ => min_le_min (raised i) le_rfl)

/-- The same finite set of exceptional inputs works on every sample,
even when the input domain is infinite. -/
theorem split (hd : Bound E d) :
    ∃ S : Finset X, ∃ w : I → ℚ, S.card ≤ d ∧ (∀ i, 1 ≤ w i) ∧
      (∏ i, w i) ≤ 4^d ∧ ∀ x ∉ S, cost w (E x) < 1/2 := by
  let P (n : ℕ) := ∃ S : Finset X, ∃ w, Certificate E S w ∧ S.card = n
  have base : P 0 := by
    refine ⟨∅,fun _ => 1,⟨by simp,by simp,?_⟩,rfl⟩
    intro T ht
    have e := Finset.subset_empty.mp ht
    simp [e,volume,degree]
  obtain ⟨S,w,h,eq⟩ := Nat.findGreatest_spec (Nat.zero_le d) base
  have le := hd S h.dense
  refine ⟨S,w,le,h.1,h.2.1.trans (pow_le_pow_right₀ (by norm_num) le),?_⟩
  intro x hx
  by_contra! he
  obtain ⟨z,hz⟩ := h.extend hx he
  have hb := Nat.le_findGreatest (P := P) (hd _ hz.dense) ⟨_,_,hz,rfl⟩
  rw [Finset.card_insert_of_notMem hx] at hb
  omega

#print axioms split

end SampleCompression.SeedResearch.Support
