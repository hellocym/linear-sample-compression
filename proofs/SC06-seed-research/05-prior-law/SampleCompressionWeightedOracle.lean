import SampleCompressionDistributedPrior

/-! A fixed prior can be certified by a weighted rather than pointwise
oracle. Multiplicative updates on the examples construct a distributed
posterior; its relative entropy does not increase under averaging. -/
namespace SampleCompression.SeedResearch
open scoped BigOperators
universe u
variable {X : Type u}

noncomputable def sampleErrorMass (C : Finset (X→Bool)) (q : (X→Bool)→ℝ) (z : X×Bool) : ℝ :=
  ∑ g∈C.filter (fun g => g z.1≠z.2),q g

noncomputable def klMass (C : Finset (X→Bool)) (q p : (X→Bool)→ℝ) : ℝ :=
  ∑ g∈C,q g*Real.log (q g/p g)

def PosteriorBudget (C : Finset (X→Bool)) (p q : (X→Bool)→ℝ) (B : ℕ) : Prop :=
  NormalPrior C q ∧ (∀ g∈C,0<q g → 0<p g) ∧ klMass C q p≤(B:ℝ)*Real.log 2

def WeightedKLOracle (C : Finset (X→Bool)) (S : Sample X) (p : (X→Bool)→ℝ) (B : ℕ) : Prop :=
  ∀ w : X×Bool→ℝ,(∀ z∈S,0≤w z) → (∑ z∈S,w z)=1 →
    ∃ q,PosteriorBudget C p q B ∧ (∑ z∈S,w z*sampleErrorMass C q z)≤1/8

theorem sampleErrorMass_nonneg {C : Finset (X→Bool)} {q : (X→Bool)→ℝ}
    (hq : ∀ g∈C,0≤q g) (z : X×Bool) : 0≤sampleErrorMass C q z :=
  Finset.sum_nonneg (fun g hg => hq g (Finset.mem_filter.mp hg).1)

theorem sampleErrorMass_le_one {C : Finset (X→Bool)} {q : (X→Bool)→ℝ}
    (hq : NormalPrior C q) (z : X×Bool) : sampleErrorMass C q z≤1 := by
  classical
  unfold sampleErrorMass
  rw [← hq.2]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro g hg _
  exact hq.1 g hg

theorem error_correct_sum (C : Finset (X→Bool)) (q : (X→Bool)→ℝ) (z : X×Bool) :
    sampleErrorMass C q z+(∑ g∈C.filter (fun g => g z.1=z.2),q g)=∑ g∈C,q g := by
  classical
  unfold sampleErrorMass
  rw [add_comm]
  exact Finset.sum_filter_add_sum_filter_not C (fun g => g z.1=z.2) q

/-- The scalar update log(1+e/2) is at least e/3 for 0<=e<=1. -/
theorem log_update_ge {e : ℝ} (he : 0≤e) (he' : e≤1) :
    e/3≤Real.log (1+e/2) := by
  have hp : 0<1+e/2 := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have heq : 1-(1+e/2)⁻¹=e/(2+e) := by
    have h2 : 0<2+e := by linarith
    field_simp [h2.ne',hp.ne']; ring
  have h2 : 0<2+e := by linarith
  have hle : e/3≤e/(2+e) := div_le_div_of_nonneg_left he h2 (by linarith)
  rw [← heq] at hle
  linarith

/-- Scaling total posterior mass by n commutes with the KL cost.
Adding a unit posterior uses the log-sum inequality at each row. -/
theorem cumulative_kl_step (C : Finset (X→Bool)) (p R q : (X→Bool)→ℝ)
    (n : ℕ) (hp : NormalPrior C p) (hR : ∀ g∈C,0≤R g)
    (hS : ∀ g∈C,0<R g → 0<(n:ℝ)*p g)
    (hq : NormalPrior C q) (hs : ∀ g∈C,0<q g → 0<p g) :
    klMass C (fun g => R g+q g) (fun g => ((n:ℝ)+1)*p g)≤
      klMass C R (fun g => (n:ℝ)*p g)+klMass C q p := by
  classical
  have hpoint (g : X→Bool) (hg : g∈C) :
      (R g+q g)*Real.log ((R g+q g)/(((n:ℝ)+1)*p g))≤
        R g*Real.log (R g/((n:ℝ)*p g))+q g*Real.log (q g/p g) := by
    let a (i : Bool) := if i then R g else q g
    let b (i : Bool) := if i then (n:ℝ)*p g else p g
    have hh := finite_log_sum (Finset.univ : Finset Bool) a b
      (fun i _ => by cases i with | false => exact hq.1 g hg | true => exact hR g hg)
      (fun i _ => by cases i with | false => exact hp.1 g hg | true => exact mul_nonneg (Nat.cast_nonneg _) (hp.1 g hg))
      (fun i _ => by cases i with | false => exact hs g hg | true => exact hS g hg)
    simp [a,b] at hh
    simpa [add_mul,add_comm,add_left_comm,add_assoc] using hh
  unfold klMass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hpoint

theorem weighted_oracle_to_prior (C : Finset (X→Bool)) (S : Sample X)
    (p : (X→Bool)→ℝ) (B : ℕ) (hp : NormalPrior C p)
    (horacle : WeightedKLOracle C S p B) : PriorWeakLaw C S p B := by
  classical
  by_cases hS : S.Nonempty
  · have hcard : 0<S.card := Finset.card_pos.mpr hS
    let m := S.card
    let T := 48*m
    have hT : 0<T := by dsimp [T,m]; omega
    have iter (n : ℕ) :
        ∃ (R : (X→Bool)→ℝ) (W : X×Bool→ℝ),
          (∀ g∈C,0≤R g) ∧ (∑ g∈C,R g)=n ∧
          (∀ g∈C,0<R g → 0<(n:ℝ)*p g) ∧
          klMass C R (fun g => (n:ℝ)*p g)≤(n:ℝ)*B*Real.log 2 ∧
          (∀ z∈S,0<W z) ∧ (∑ z∈S,W z)≤(m:ℝ)*(17/16)^n ∧
          (∀ z∈S,sampleErrorMass C R z≤3*Real.log (W z)) := by
      induction n with
      | zero =>
        refine ⟨fun _ => 0,fun _ => 1,by simp,by simp,by simp,?_,by simp,?_,?_⟩
        · simp [klMass]
        · simp [m]
        · simp [sampleErrorMass]
      | succ n ih =>
        obtain ⟨R,W,hR,hR1,hRs,hRkl,hW,hWsum,hlog⟩ := ih
        let A := ∑ z∈S,W z
        obtain ⟨z0,hz0⟩ := hS
        have hA : 0<A := (hW z0 hz0).trans_le
          (Finset.single_le_sum (fun z hz => (hW z hz).le) hz0)
        let w (z : X×Bool) := W z/A
        have hw : ∀ z∈S,0≤w z := fun z hz => div_nonneg (hW z hz).le hA.le
        have hw1 : ∑ z∈S,w z=1 := by
          simp only [w,div_eq_mul_inv,← Finset.sum_mul]
          change A*A⁻¹=1
          exact mul_inv_cancel₀ hA.ne'
        obtain ⟨q,⟨hq,hs,hkl⟩,herr⟩ := horacle w hw hw1
        let R' (g : X→Bool) := R g+q g
        let W' (z : X×Bool) := W z*(1+sampleErrorMass C q z/2)
        refine ⟨R',W',?_,?_,?_,?_,?_,?_,?_⟩
        · exact fun g hg => add_nonneg (hR g hg) (hq.1 g hg)
        · simp only [R',Finset.sum_add_distrib,hR1,hq.2,Nat.cast_succ]
        · intro g hg hpos
          have hp0 : 0<p g := by
            by_contra! hn
            have he := le_antisymm hn (hp.1 g hg)
            have hqz : q g=0 := by
              by_contra hne
              have hh := hs g hg (lt_of_le_of_ne (hq.1 g hg) (Ne.symm hne))
              linarith
            have hRz : R g=0 := by
              by_contra hne
              have hh := hRs g hg (lt_of_le_of_ne (hR g hg) (Ne.symm hne))
              rw [he,mul_zero] at hh
              exact (lt_irrefl _ hh)
            simp [R',hqz,hRz] at hpos
          positivity
        · rw [Nat.cast_succ]
          exact (cumulative_kl_step C p R q n hp hR hRs hq hs).trans (by linarith)
        · intro z hz
          have he := sampleErrorMass_nonneg (C:=C) hq.1 z
          exact mul_pos (hW z hz) (by linarith)
        · have hE : (∑ z∈S,W z*sampleErrorMass C q z)≤A/8 := by
            have he : (∑ z∈S,w z*sampleErrorMass C q z)=(∑ z∈S,W z*sampleErrorMass C q z)/A := by
              simp only [w,div_eq_mul_inv,Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro z _
              ring
            rw [he,div_le_iff₀ hA] at herr
            linarith
          have hs : (∑ z∈S,W' z)=A+(∑ z∈S,W z*sampleErrorMass C q z)/2 := by
            unfold W'
            simp only [mul_add,mul_one,Finset.sum_add_distrib,div_eq_mul_inv]
            rw [Finset.sum_mul]
            congr 1
            apply Finset.sum_congr rfl
            intro z _
            ring
          rw [hs,pow_succ]
          have hA' : A≤(m:ℝ)*(17/16)^n := hWsum
          nlinarith only [hE,hA']
        · intro z hz
          have he := sampleErrorMass_nonneg (C:=C) hq.1 z
          have he' := sampleErrorMass_le_one hq z
          have hu : sampleErrorMass C R' z=sampleErrorMass C R z+sampleErrorMass C q z := by
            simp [sampleErrorMass,R',Finset.sum_add_distrib]
          rw [hu]
          have hh := log_update_ge he he'
          dsimp [W']
          rw [Real.log_mul (hW z hz).ne' (by linarith : 1+sampleErrorMass C q z/2≠0)]
          linarith only [hlog z hz,hh]
    obtain ⟨R,W,hR,hR1,hRs,hRkl,hW,hWsum,hlog⟩ := iter T
    have hT' : 0<(T:ℝ) := by exact_mod_cast hT
    have hm' : 0<(m:ℝ) := by exact_mod_cast hcard
    let q (g : X→Bool) := R g/T
    have hq : ∀ g∈C,0≤q g := fun g hg => div_nonneg (hR g hg) hT'.le
    have hq1 : ∑ g∈C,q g=1 := by
      simp only [q,div_eq_mul_inv,← Finset.sum_mul,hR1,mul_inv_cancel₀ hT'.ne']
    have hs : ∀ g∈C,0<q g → 0<p g := by
      intro g hg h
      have hRpos : 0<R g := (div_pos_iff.mp h).elim (fun he => he.1)
        (fun he => (not_lt_of_ge hT'.le he.2).elim)
      have hh := hRs g hg hRpos
      exact (mul_pos_iff.mp hh).elim (fun he => he.2) (fun he => (not_lt_of_ge hT'.le he.1).elim)
    refine ⟨hp.1,hp.2,q,hq,hq1,hs,?_,?_⟩
    · intro z hz
      have hWz : W z≤(m:ℝ)*(17/16)^T :=
        (Finset.single_le_sum (fun t ht => (hW t ht).le) hz).trans hWsum
      have hlogz := Real.log_le_log (hW z hz) hWz
      rw [Real.log_mul hm'.ne' (by positivity : (17/16:ℝ)^T≠0),Real.log_pow] at hlogz
      have hmLog := Real.log_le_sub_one_of_pos hm'
      have h17 := Real.log_le_sub_one_of_pos (by norm_num : 0<(17/16:ℝ))
      have he : sampleErrorMass C R z≤(T:ℝ)/4 := by
        have hTval : (T:ℝ)=48*(m:ℝ) := by dsimp [T]; push_cast; ring
        have hh := mul_le_mul_of_nonneg_left h17 hT'.le
        linarith only [hlog z hz,hlogz,hmLog,hh,hTval]
      have heq : sampleErrorMass C q z=sampleErrorMass C R z/T := by simp only [sampleErrorMass,q,div_eq_mul_inv,← Finset.sum_mul]
      have hqErr : sampleErrorMass C q z≤1/4 := by rw [heq,div_le_iff₀ hT']; linarith
      have hh := error_correct_sum C q z
      rw [hq1] at hh
      linarith
    · have he : klMass C R (fun g => (T:ℝ)*p g)=(T:ℝ)*klMass C q p := by
        unfold klMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g hg
        have heq : R g/((T:ℝ)*p g)=(R g/T)/p g := by rw [div_div]
        rw [heq]
        change R g*Real.log ((R g/T)/p g)=(T:ℝ)*(R g/T*Real.log ((R g/T)/p g))
        field_simp
      rw [he] at hRkl
      change klMass C q p≤(B:ℝ)*Real.log 2
      apply le_of_mul_le_mul_left _ hT'
      simpa only [mul_assoc] using hRkl
  · have hE : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨hp.1,hp.2,p,hp.1,hp.2,fun _ _ h => h,?_,?_⟩
    · simp [hE]
    · have hzero : klMass C p p=0 := by
        unfold klMass
        apply Finset.sum_eq_zero
        intro g hg
        by_cases h : p g=0 <;> simp [h]
      change klMass C p p≤(B:ℝ)*Real.log 2
      rw [hzero]
      positivity

#print axioms cumulative_kl_step
#print axioms weighted_oracle_to_prior
end SampleCompression.SeedResearch
