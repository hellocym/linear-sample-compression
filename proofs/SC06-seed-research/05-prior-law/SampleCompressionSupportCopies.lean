import SampleCompressionSupportUniform

/-! Split each factor into r copies. Each input reads just one copy
of each incident factor. The assignment can be changed at every new input. -/
namespace SampleCompression.SeedResearch.Support
open Probe SideInformation
open scoped Classical
variable {X I : Type} {r d : ℕ} {E : X → Finset I}

noncomputable def copies (E : X → Finset I) (a : X → I → Fin r) (x : X) :=
  (E x).image (fun i => (i,a x i))

lemma mem_copies {x : X} {i : I} {j : Fin r} {a : X → I → Fin r} :
    (i,j) ∈ copies E a x ↔ i ∈ E x ∧ a x i = j := by
  simp [copies]

lemma vol_congr {T : Finset X} {A B : X → Finset I} (i : I)
    (h : ∀ x ∈ T, A x = B x) : volume A T i = volume B T i := by
  unfold volume degree
  refine congrArg (fun U : Finset X => 1+2*(U.card:ℚ)) ?_
  apply Finset.filter_congr
  intro y hy
  rw [h y hy]

variable [Fintype I]

def CopiesBound (E : X → Finset I) (r d : ℕ) : Prop :=
  ∀ a : X → I → Fin r, Bound (copies E a) d

lemma change_at {S : Finset X} {a : X → I → Fin r} {z : I × Fin r → ℚ}
    (h : Certificate (copies E a) S z) {x : X} (hx : x ∉ S) (b : I → Fin r) :
    Certificate (copies E (Function.update a x b)) S z := by
  refine ⟨h.1,h.2.1,fun T ht => ?_⟩
  have he (i : I × Fin r) :
      volume (copies E (Function.update a x b)) T i = volume (copies E a) T i := by
    apply vol_congr
    intro y hy
    have ne : y ≠ x := by rintro rfl; exact hx (ht hy)
    simp only [copies,Function.update_of_ne ne]
  simp_rw [he]
  exact h.2.2 T ht

theorem prices (hd : CopiesBound E r d) (hr : 0 < r) :
    ∃ S : Finset X, ∃ w : I → ℚ, S.card ≤ d ∧ (∀ i, 1 ≤ w i) ∧
      (∏ i, w i)^r ≤ 4^d ∧ ∀ x ∉ S, cost w (E x) < 1/2 := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let P (n : ℕ) := ∃ S : Finset X, ∃ a : X → I → Fin r, ∃ z,
    Certificate (copies E a) S z ∧ S.card = n
  have base : P 0 := by
    refine ⟨∅,fun _ _ => 0,fun _ => 1,⟨by simp,by simp,?_⟩,rfl⟩
    intro T ht
    have e := Finset.subset_empty.mp ht
    simp [e,volume,degree]
  obtain ⟨S,a,z,h,eq⟩ := Nat.findGreatest_spec (Nat.zero_le d) base
  have le := hd a S h.dense
  choose b _ hb using fun i : I =>
    Finset.exists_min_image Finset.univ (fun j : Fin r => z (i,j)) Finset.univ_nonempty
  let w (i) := z (i,b i)
  refine ⟨S,w,le,fun i => h.1 _,?_,?_⟩
  · have hp : (∏ i, w i)^r = ∏ p : I × Fin r, w p.1 := by
      rw [Fintype.prod_prod_type]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow]
    rw [hp]
    apply le_trans _ (h.2.1.trans (pow_le_pow_right₀ (by norm_num) le))
    exact prod_mono (fun i _ => (by norm_num : (0:ℚ) ≤ 1).trans (h.1 _))
      (fun i _ => hb _ _ (Finset.mem_univ _))
  intro x hx
  by_contra! he
  have hc : cost z (copies E (Function.update a x b) x) = cost w (E x) := by
    simp only [cost,copies,Function.update_self]
    exact Finset.sum_image (fun i _ k _ h => congrArg Prod.fst h)
  rw [← hc] at he
  obtain ⟨v,hv⟩ := (change_at h hx b).extend hx he
  have hn := Nat.le_findGreatest (P := P) (hd _ _ hv.dense) ⟨_,_,_,hv,rfl⟩
  rw [Finset.card_insert_of_notMem hx] at hn
  omega

#print axioms prices

theorem split_copies (hd : CopiesBound E r d) (hr : 0 < r) :
    ∃ F : Finset X, ∃ w, F.card ≤ d ∧ Cheap (remove E F) w (2*d/r) := by
  obtain ⟨F,w,hf,hw,hp,hx⟩ := prices hd hr
  let b := 2*d/r
  have low (x) : cost w (remove E F x) < 1/2 := by
    unfold remove
    split
    · norm_num [cost]
    exact hx x (by assumption)
  have small : ∏ i, w i < (2:ℚ)^(b+1) := by
    by_contra! h
    have he := (pow_le_pow_left₀ (by positivity) h r).trans hp
    rw [← pow_mul,mul_comm (b+1) r,show (4:ℚ) = 2^2 by norm_num,← pow_mul] at he
    exact (Nat.lt_mul_div_succ (2*d) hr).not_ge
      ((pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp he)
  by_cases hb : b = 0
  · rw [hb,pow_one] at small
    have empty (x) : remove E F x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have nn (j) : 0 ≤ (w j)⁻¹ := inv_nonneg.mpr (by linarith [hw j])
      have hh : (w i)⁻¹ < 1/2 :=
        lt_of_le_of_lt (Finset.single_le_sum (fun j _ => nn j) hi) (low x)
      rw [← one_div,div_lt_div_iff₀ (by linarith [hw i]) (by norm_num)] at hh
      have hle : w i ≤ ∏ j, w j := by
        calc
          _ = ∏ j, if i = j then w j else 1 := by simp
          _ ≤ _ := by
            apply prod_mono
            · intro j _; split <;> linarith [hw j]
            intro j _
            split
            · exact le_rfl
            exact hw _
      linarith
    refine ⟨F,fun _ => 1,hf,fun _ => le_rfl,?_,?_⟩
    · change _ ≤ (4:ℚ)^b
      simp [hb]
    intro x
    rw [empty]
    norm_num [cost]
  refine ⟨F,w,hf,hw,small.le.trans ?_,low⟩
  change _ ≤ (4:ℚ)^b
  rw [show (4:ℚ) = 2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem compress_copies {G : I → Set (X → Bool)} (hd : CopiesBound E r d) (hr : 0 < r)
    (hl : ∀ i, Compressible (G i) r) (f : Table X I) :
    Compressible (Model E f G) (124*d) := by
  obtain ⟨F,w,hf,h⟩ := split_copies hd hr
  have side := residual h hr hl f
  have le := Nat.mul_div_le (2*d) r
  have eq : r*(2*(2*d/r)) = 2*(r*(2*d/r)) := by ring
  by_cases hz : d = 0
  · subst d
    simp only [mul_zero,Nat.zero_div] at side ⊢
    exact compressible_mono (restore F (zeroBits side)) (by omega)
  apply compressible_mono (restore F (eliminate_all FiniteTransport.bit_elimination side))
  omega

#print axioms compress_copies

end SampleCompression.SeedResearch.Support
