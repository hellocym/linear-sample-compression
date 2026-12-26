import SampleCompressionExchangeSlice

/-! The signed product test for every subset of inputs. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {k : ℕ} {F : Finset (Sample X)}
variable {T : Sample X} {D : Finset X} {f : X × Bool → ℚ}

noncomputable def test (f : X × Bool → ℚ) (D : Finset X) (T : Sample X) :=
  ∏ p ∈ T, if p.1 ∈ D then f p else 1

lemma unique (hr : Realizable H T) {p q : X × Bool} (hp : p ∈ T) (hq : q ∈ T)
    (he : p.1 = q.1) : p = q := by
  obtain ⟨g,_,hg⟩ := hr
  exact Prod.ext he ((hg _ _ hp).symm.trans ((congrArg g he).trans (hg _ _ hq)))

lemma drop_input (hr : Realizable H T) {p} (hp : p ∈ T) :
    test f (D.erase p.1) T = test f D (T.erase p) := by
  unfold test
  rw [← Finset.prod_erase_mul T _ hp,ite_eq_right (Finset.notMem_erase _ _),mul_one]
  apply Finset.prod_congr rfl
  intro q hq
  obtain ⟨ne,hq⟩ := Finset.mem_erase.mp hq
  have hn : q.1 ≠ p.1 := fun he => ne (unique hr hq hp he)
  simp [hn]

lemma delete_sum (hr : Realizable H T) (D : Finset X) (f : X × Bool → ℚ) :
    ∑ p ∈ T, (test f D (T.erase p) - test f D T) =
    ∑ i ∈ D, (test f (D.erase i) T - test f D T) := by
  let g (i : X) := test f (D.erase i) T - test f D T
  have zero (i : X) (hi : i ∉ D) : g i = 0 := by simp [g,Finset.erase_eq_of_notMem hi]
  have one (p : X × Bool) (hp : p ∈ T) :
      test f D (T.erase p) - test f D T = ∑ i ∈ D, if i = p.1 then g i else 0 := by
    rw [← drop_input hr hp,Finset.sum_ite_eq' D p.1 g]
    by_cases hi : p.1 ∈ D
    · exact (ite_eq_left hi).symm
    rw [ite_eq_right hi]
    exact zero _ hi
  rw [Finset.sum_congr rfl one,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change _ = g i
  by_cases h : ∃ p ∈ T, i = p.1
  · obtain ⟨p,hp,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem p hp]
    · simp
    intro q hq ne
    exact ite_eq_right (fun e => ne (unique hr hq hp e.symm))
  push Not at h
  rw [Finset.sum_eq_zero (fun p hp => ite_eq_right (h p hp))]
  symm
  apply sub_eq_zero.mpr
  apply Finset.prod_congr rfl
  intro p hp
  simp [(h p hp).symm]

lemma step_test {x : X} (hx : Fresh T x) (D : Finset X) (p : X × Bool)
    (hf : ∀ i, f (i,false) + f (i,true) = 2) :
    test f D (swapIn T p x false) + test f D (swapIn T p x true) =
      2 * test f D (T.erase p) := by
  have ne (b : Bool) : (x,b) ∉ T.erase p := fun h => hx b (Finset.mem_of_mem_erase h)
  simp only [test,swapIn,Finset.prod_insert (ne _),← add_mul]
  by_cases h : x ∈ D
  · simp only [ite_eq_left h,hf]
  simp only [ite_eq_right h,one_add_one_eq_two]

def Balanced (F : Finset (Sample X)) (w : ↥F → ℚ) : Prop :=
  ∀ (f : X × Bool → ℚ), (∀ i, f (i,false) + f (i,true) = 2) →
    ∀ D : Finset X, ∑ t : ↥F, w t * test f D t.val = 1

theorem balanced {x : ↥F → X} {w : ↥F → ℚ} (h : Core H k F)
    (hx : ∀ t, Move H F t.val (x t)) (hn : ∑ t, w t = 1)
    (hw : Flow F k x w) : Balanced F w := by
  intro f hf D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D.Nonempty
    · have he := hw (test f D)
      have step (t : ↥F) :
          (∑ p ∈ t.val, (test f D (swapIn t.val p (x t) false) +
            test f D (swapIn t.val p (x t) true))) =
          2*((∑ i ∈ D, (test f (D.erase i) t.val - test f D t.val)) +
            (k:ℚ)*test f D t.val) := by
        simp_rw [step_test (hx t).1 D _ hf]
        rw [← Finset.mul_sum,← delete_sum (h.legal t.val t.property).1,
          Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,(h.legal t.val t.property).2,
          sub_add_cancel]
      simp_rw [step] at he
      let m := ∑ t : ↥F, w t * test f D t.val
      have eq : ∑ t : ↥F, w t * (2*((∑ i ∈ D, (test f (D.erase i) t.val -
          test f D t.val)) + (k:ℚ)*test f D t.val)) =
          2*((D.card:ℚ)*(1-m) + (k:ℚ)*m) := by
        have hh : ∑ t : ↥F, w t * ∑ i ∈ D, (test f (D.erase i) t.val - test f D t.val) =
            (D.card:ℚ)*(1-m) := by
          simp only [Finset.mul_sum,mul_sub]
          rw [Finset.sum_comm]
          have hh (i) (hi : i ∈ D) :
              ∑ t : ↥F, (w t * test f (D.erase i) t.val - w t * test f D t.val) = 1-m := by
            rw [Finset.sum_sub_distrib,ih _ (Finset.erase_ssubset hi)]
          rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul,mul_sub]
        simp only [mul_left_comm (w _) 2,← Finset.mul_sum,mul_add,Finset.sum_add_distrib,
          mul_left_comm (w _) (k:ℚ),hh]
        rfl
      rw [eq] at he
      change 2*(k:ℚ)*m = _ at he
      have hp : 0 < (D.card:ℚ) := by exact_mod_cast Finset.card_pos.mpr hd
      apply mul_left_cancel₀ hp.ne'
      change (D.card:ℚ)*m = _
      linarith
    simp [Finset.not_nonempty_iff_eq_empty.mp hd,test]
    exact hn

theorem Core.law (h : Core H k F) :
    ∃ w : ↥F → ℚ, (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧ Balanced F w := by
  obtain ⟨x,w,hx,hp,hn,hw⟩ := h.flow
  exact ⟨w,hp,hn,balanced h hx hn hw⟩

#print axioms Core.law

end SampleCompression.SeedResearch.Exchange
