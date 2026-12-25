import SampleCompressionWeightedOracle

/-! A prior tail probability for every weighted sample suffices for a
KL-bounded weak posterior. Conditioning on a high-accuracy event costs
exactly its negative log prior mass. Conversely a pointwise weak posterior
forces a nontrivial prior tail, with a constant loss in threshold/budget. -/
namespace SampleCompression.SeedResearch
open scoped BigOperators
universe u
variable {X : Type u}

noncomputable def weightedErr (S : Sample X) (w : X×Bool→ℝ) (g : X→Bool) : ℝ :=
  ∑ z∈S,if g z.1≠z.2 then w z else 0

theorem weighted_error_exchange (C : Finset (X→Bool)) (S : Sample X)
    (w : X×Bool→ℝ) (q : (X→Bool)→ℝ) :
    (∑ z∈S,w z*sampleErrorMass C q z)=∑ g∈C,q g*weightedErr S w g := by
  classical
  unfold sampleErrorMass weightedErr
  simp only [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : g z.1≠z.2 <;> simp [h,mul_comm]

theorem weightedErr_nonneg (S : Sample X) (w : X×Bool→ℝ)
    (hw : ∀ z∈S,0≤w z) (g : X→Bool) : 0≤weightedErr S w g := by
  classical
  unfold weightedErr
  exact Finset.sum_nonneg (fun z hz => by split <;> simp [hw z hz])

noncomputable def conditionedPrior (E : Finset (X→Bool)) (p : (X→Bool)→ℝ) (g : X→Bool) : ℝ :=
  by classical exact if g∈E then p g/(∑ f∈E,p f) else 0

theorem conditioned_prior_budget {C E : Finset (X→Bool)} {p : (X→Bool)→ℝ}
    {B : ℕ} (hEC : E⊆C) (hp : NormalPrior C p)
    (hM : 1≤(2:ℝ)^B*(∑ g∈E,p g)) :
    PosteriorBudget C p (conditionedPrior E p) B := by
  classical
  let M := ∑ g∈E,p g
  have hMpos : 0<M := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(2:ℝ)^B) h
    exact (not_le_of_gt (by norm_num : (0:ℝ)<1)) (hM.trans hh)
  let q := conditionedPrior E p
  have hq (g : X→Bool) (hg : g∈C) : 0≤q g := by
    by_cases he : g∈E
    · simpa [q,conditionedPrior,he] using div_nonneg (hp.1 g hg) hMpos.le
    · simp [q,conditionedPrior,he]
  have hq1 : ∑ g∈C,q g=1 := by
    unfold q conditionedPrior
    rw [← Finset.sum_filter]
    have he : C.filter (fun g => g∈E)=E := by
      ext g
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hEC h,h⟩⟩
    rw [he]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    change M*M⁻¹=1
    exact mul_inv_cancel₀ hMpos.ne'
  have hs (g : X→Bool) (hg : g∈C) (hpos : 0<q g) : 0<p g := by
    by_cases he : g∈E
    · have hh : 0<p g/M := by simpa [q,conditionedPrior,he] using hpos
      exact (div_pos_iff.mp hh).elim (fun h => h.1) (fun h => (not_lt_of_ge hMpos.le h.2).elim)
    · simp [q,conditionedPrior,he] at hpos
  have hkl : klMass C q p=Real.log (1/M) := by
    unfold klMass
    have hpt (g : X→Bool) (hg : g∈C) : q g*Real.log (q g/p g)=q g*Real.log (1/M) := by
      by_cases he : g∈E
      · rcases (hp.1 g hg).eq_or_lt with hz | hpos
        · simp [q,conditionedPrior,he,← hz]
        · have heq : (p g/M)/p g=1/M := by field_simp
          have hqeq : q g=p g/M := by simp [q,conditionedPrior,he,M]
          rw [hqeq,heq]
      · simp [q,conditionedPrior,he]
    rw [Finset.sum_congr rfl hpt,← Finset.sum_mul,hq1,one_mul]
  refine ⟨⟨hq,hq1⟩,hs,?_⟩
  rw [hkl]
  have he : 1/M≤(2:ℝ)^B := (div_le_iff₀ hMpos).mpr hM
  have hh := Real.log_le_log (by positivity : 0<1/M) he
  rw [Real.log_pow] at hh
  exact hh

/-- Every weighting gives the prior an exponentially large enough tail
of candidates making weighted error <=1/8. -/
def WeightedPriorTail (C : Finset (X→Bool)) (S : Sample X) (p : (X→Bool)→ℝ)
    (B : ℕ) : Prop :=
  ∀ w : X×Bool→ℝ,(∀ z∈S,0≤w z) → (∑ z∈S,w z)=1 →
    1≤(2:ℝ)^B*(∑ g∈C.filter (fun g => weightedErr S w g≤1/8),p g)

theorem tail_to_weighted_oracle {C : Finset (X→Bool)} {S : Sample X} {p : (X→Bool)→ℝ}
    {B : ℕ} (hp : NormalPrior C p) (h : WeightedPriorTail C S p B) :
    WeightedKLOracle C S p B := by
  classical
  intro w hw hw1
  let E := C.filter (fun g => weightedErr S w g≤1/8)
  let q := conditionedPrior E p
  have hm := h w hw hw1
  have hq : PosteriorBudget C p q B := conditioned_prior_budget (Finset.filter_subset _ _) hp hm
  refine ⟨q,hq,?_⟩
  rw [weighted_error_exchange]
  calc
    _ ≤ ∑ g∈C,q g*(1/8) := Finset.sum_le_sum (fun g hg => by
      by_cases he : g∈E
      · exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp he).2 (hq.1.1 g hg)
      · simp [q,conditionedPrior,he])
    _ = _ := by rw [← Finset.sum_mul,hq.1.2,one_mul]

theorem tail_to_prior_weak {C : Finset (X→Bool)} {S : Sample X} {p : (X→Bool)→ℝ}
    {B : ℕ} (hp : NormalPrior C p) (h : WeightedPriorTail C S p B) :
    PriorWeakLaw C S p B :=
  weighted_oracle_to_prior C S p B hp (tail_to_weighted_oracle hp h)

/-- Global seed construction target expressed entirely as weighted prior tails. -/
def TailSeedPool (H : Set (X→Bool)) (r B : ℕ) : Prop :=
  ∃ (pool : Sample X→Finset (X→Bool)) (p : Sample X→(X→Bool)→ℝ),
    ∀ S,Realizable H S → ∃ K : Sample X,K⊆S ∧ K.card≤r ∧
      NormalPrior (pool K) (p K) ∧ WeightedPriorTail (pool K) S (p K) B

theorem prior_of_tail_seed_pool {H : Set (X→Bool)} {r B : ℕ}
    (h : TailSeedPool H r B) : PriorSeedPool H r B := by
  obtain ⟨pool,p,hpool⟩ := h
  refine ⟨pool,p,?_⟩
  intro S hs
  obtain ⟨K,hKS,hKr,hp,ht⟩ := hpool S hs
  exact ⟨K,hKS,hKr,tail_to_prior_weak hp ht⟩

/-- A KL-bounded posterior with at least 1/4 of its mass in E forces
the prior mass of E to be at least 2^(-4(B+1)). This uses one tilted
reference law and the finite log-sum inequality. -/
theorem event_mass_from_kl {C E : Finset (X→Bool)} {p q : (X→Bool)→ℝ} {B : ℕ}
    (hEC : E⊆C) (hp : NormalPrior C p) (hq : NormalPrior C q)
    (hs : ∀ g∈C,0<q g → 0<p g) (hkl : klMass C q p≤(B:ℝ)*Real.log 2)
    (hQ : 1/4≤∑ g∈E,q g) :
    1≤(2:ℝ)^(4*(B+1))*(∑ g∈E,p g) := by
  classical
  let P := ∑ g∈E,p g
  let Q := ∑ g∈E,q g
  have hP : 0<P := by
    by_contra! hn
    have hz (g : X→Bool) (hg : g∈E) : q g=0 := by
      by_contra hne
      have hqpos := lt_of_le_of_ne (hq.1 g (hEC hg)) (Ne.symm hne)
      have hppos := hs g (hEC hg) hqpos
      exact (not_lt_of_ge hn) (hppos.trans_le
        (Finset.single_le_sum (fun f hf => hp.1 f (hEC hf)) hg))
    have hzero : Q=0 := Finset.sum_eq_zero hz
    change 1/4≤Q at hQ
    linarith
  have hP1 : P≤1 := by
    rw [← hp.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hEC (fun g hg _ => hp.1 g hg)
  let r (g : X→Bool) := if g∈E then p g/P else p g
  have hr (g : X→Bool) (hg : g∈C) : 0≤r g := by
    unfold r
    split
    · exact div_nonneg (hp.1 g hg) hP.le
    · exact hp.1 g hg
  have hrs (g : X→Bool) (hg : g∈C) (hpos : 0<q g) : 0<r g := by
    unfold r
    split
    · exact div_pos (hs g hg hpos) hP
    · exact hs g hg hpos
  have hf : C.filter (fun g => g∈E)=E := by
    ext g
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hEC h,h⟩⟩
  have hr1 : (∑ g∈C,r g)=2-P := by
    calc
      _ = ∑ g∈C,(p g+(if g∈E then p g/P-p g else 0)) := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases h : g∈E <;> simp [r,h]
      _ = (∑ g∈C,p g)+∑ g∈E,(p g/P-p g) := by rw [Finset.sum_add_distrib,← Finset.sum_filter,hf]
      _ = _ := by
        rw [hp.2,Finset.sum_sub_distrib]
        simp only [div_eq_mul_inv,← Finset.sum_mul]
        change 1+(P*P⁻¹-P)=2-P
        rw [mul_inv_cancel₀ hP.ne']
        ring
  have hsum := finite_log_sum C q r hq.1 hr hrs
  rw [hq.2,one_mul,hr1] at hsum
  have hpt (g : X→Bool) (hg : g∈C) :
      q g*Real.log (q g/r g)=q g*Real.log (q g/p g)+(if g∈E then q g*Real.log P else 0) := by
    by_cases h : g∈E
    · rcases (hq.1 g hg).eq_or_lt with hz | hpos
      · simp [← hz]
      · have hpg := hs g hg hpos
        have he : q g/(p g/P)=q g/p g*P := by field_simp
        simp only [r,h,ite_true,he]
        rw [Real.log_mul (div_ne_zero hpos.ne' hpg.ne') hP.ne']
        ring
    · simp [r,h]
  have heq : (∑ g∈C,q g*Real.log (q g/r g))=klMass C q p+Q*Real.log P := by
    rw [Finset.sum_congr rfl hpt,Finset.sum_add_distrib,← Finset.sum_filter,hf,← Finset.sum_mul]
    rfl
  rw [heq] at hsum
  have hlog : Real.log (2-P)≤Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by linarith : 2-P≠0),Real.log_one,zero_sub] at hsum
  have hPlog : 0≤-Real.log P := by
    have hh := Real.log_nonpos hP.le hP1
    linarith
  change 1/4≤Q at hQ
  have hmul := mul_le_mul_of_nonneg_right hQ hPlog
  have hbound : -Real.log P≤4*((B:ℝ)+1)*Real.log 2 := by
    linarith only [hsum,hlog,hkl,hmul]
  have hlogs : Real.log (1/P)≤Real.log ((2:ℝ)^(4*(B+1))) := by
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) hP.ne',Real.log_one,zero_sub,Real.log_pow]
    push_cast
    exact hbound
  have hh := (Real.log_le_log_iff (by positivity : 0<1/P)
    (by positivity : 0<(2:ℝ)^(4*(B+1)))).mp hlogs
  exact (div_le_iff₀ hP).mp hh

/-- Necessary tail criterion at the weaker threshold of error <=1/3.
There is a constant-factor gap between this and the sufficient 1/8
threshold; it can also be bridged by a fixed majority amplification. -/
theorem prior_weak_to_weighted_tail_lower {C : Finset (X→Bool)} {S : Sample X}
    {p : (X→Bool)→ℝ} {B : ℕ} (h : PriorWeakLaw C S p B)
    (w : X×Bool→ℝ) (hw : ∀ z∈S,0≤w z) (hw1 : ∑ z∈S,w z=1) :
    1≤(2:ℝ)^(4*(B+1))*(∑ g∈C.filter (fun g => weightedErr S w g≤1/3),p g) := by
  classical
  obtain ⟨hp,hp1,q,hq,hq1,hs,hgood,hkl⟩ := h
  let E := C.filter (fun g => weightedErr S w g≤1/3)
  have herr (z : X×Bool) (hz : z∈S) : sampleErrorMass C q z≤1/4 := by
    have hh := error_correct_sum C q z
    rw [hq1] at hh
    linarith only [hh,hgood z hz]
  have hweighted : ∑ g∈C,q g*weightedErr S w g≤1/4 := by
    rw [← weighted_error_exchange]
    calc
      _ ≤ ∑ z∈S,w z*(1/4) := Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (herr z hz) (hw z hz))
      _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]
  have hQ : 1/4≤∑ g∈E,q g := by
    have hpt (g : X→Bool) (hg : g∈C) :
        q g*(1/3)≤q g*weightedErr S w g+(if g∈E then q g*(1/3) else 0) := by
      by_cases he : g∈E
      · have hh := mul_nonneg (hq g hg) (weightedErr_nonneg S w hw g)
        simp only [he,ite_true]
        linarith
      · have he' : 1/3<weightedErr S w g := by
          by_contra! hn
          exact he (Finset.mem_filter.mpr ⟨hg,hn⟩)
        simpa [he] using mul_le_mul_of_nonneg_left he'.le (hq g hg)
    have hh := Finset.sum_le_sum (s:=C) hpt
    have hf : C.filter (fun g => g∈E)=E := by
      ext g
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
    rw [← Finset.sum_mul,hq1,one_mul,Finset.sum_add_distrib,← Finset.sum_filter,hf,← Finset.sum_mul] at hh
    linarith
  exact event_mass_from_kl (Finset.filter_subset _ _) ⟨hp,hp1⟩ ⟨hq,hq1⟩ hs hkl hQ

#print axioms event_mass_from_kl
#print axioms prior_weak_to_weighted_tail_lower

#print axioms conditioned_prior_budget
#print axioms tail_to_weighted_oracle
#print axioms tail_to_prior_weak
#print axioms prior_of_tail_seed_pool
end SampleCompression.SeedResearch
