import SampleCompressionAdaptivePrior

/-! The prior mixture can use a distributed posterior, not just select a
single component. This is the finite log-sum inequality and the
joint-to-marginal relative-entropy bound. It permits weak prediction
accuracy only after averaging local laws, with the KL cost of choosing
the mixture weights explicitly accounted for. -/
namespace SampleCompression.SeedResearch
universe u v
open scoped BigOperators

theorem finite_log_sum {I : Type u} (T : Finset I) (a b : I→ℝ)
    (ha : ∀ i∈T,0≤a i) (hb : ∀ i∈T,0≤b i)
    (hs : ∀ i∈T,0<a i → 0<b i) :
    (∑ i∈T,a i)*Real.log ((∑ i∈T,a i)/(∑ i∈T,b i))≤
      ∑ i∈T,a i*Real.log (a i/b i) := by
  classical
  let A := ∑ i∈T,a i
  let B := ∑ i∈T,b i
  have hA : 0≤A := Finset.sum_nonneg ha
  rcases hA.eq_or_lt with hz | hA'
  · have hzero (i : I) (hi : i∈T) : a i=0 := by
      have hh := Finset.single_le_sum ha hi
      exact le_antisymm (hh.trans_eq hz.symm) (ha i hi)
    change A*Real.log (A/B)≤_
    rw [← hz,zero_mul]
    have he : (∑ i∈T,a i*Real.log (a i/b i))=0 := Finset.sum_eq_zero (fun i hi => by rw [hzero i hi]; simp)
    rw [he]
  · have hB : 0<B := by
      by_contra! h
      have hzero (i : I) (hi : i∈T) : a i=0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (ha i hi) (Ne.symm hne)
        exact (not_lt_of_ge h) ((hs i hi hpos).trans_le (Finset.single_le_sum hb hi))
      have hzeroA : A=0 := Finset.sum_eq_zero hzero
      exact hA'.ne' hzeroA
    have hpoint (i : I) (hi : i∈T) :
        a i*(Real.log (A/B)-Real.log (a i/b i)) ≤ A*b i/B-a i := by
      rcases (ha i hi).eq_or_lt with hzero | hpos
      · rw [← hzero,zero_mul,sub_zero]
        exact div_nonneg (mul_nonneg hA'.le (hb i hi)) hB.le
      · have hbpos := hs i hi hpos
        have hratio : 0<A*b i/(B*a i) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hratio
        rw [Real.log_div (mul_ne_zero hA'.ne' hbpos.ne') (mul_ne_zero hB.ne' hpos.ne'),
          Real.log_mul hA'.ne' hbpos.ne',Real.log_mul hB.ne' hpos.ne'] at hlog
        have hh := mul_le_mul_of_nonneg_left hlog hpos.le
        rw [Real.log_div hA'.ne' hB.ne',Real.log_div hpos.ne' hbpos.ne']
        have hre : a i*(A*b i/(B*a i)-1)=A*b i/B-a i := by
          field_simp
        rw [hre] at hh
        linarith
    have hsum := Finset.sum_le_sum (s:=T) hpoint
    have hleft : (∑ i∈T,a i*(Real.log (A/B)-Real.log (a i/b i)))=
        A*Real.log (A/B)-(∑ i∈T,a i*Real.log (a i/b i)) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
      rfl
    have hright : (∑ i∈T,(A*b i/B-a i))=0 := by
      rw [Finset.sum_sub_distrib]
      simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
      change A*B*B⁻¹-A=0
      field_simp
      ring
    rw [hleft,hright] at hsum
    exact sub_nonpos.mp hsum

noncomputable def mixtureLaw {I : Type u} {G : Type v} [Fintype I]
    (w : I→ℝ) (p : I→G→ℝ) (g : G) : ℝ := ∑ i,w i*p i g

theorem mixture_normal {I : Type u} {G : Type v} [Fintype I] (D : Finset G)
    (w : I→ℝ) (p : I→G→ℝ)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hp : ∀ i,∀ g∈D,0≤p i g) (hp1 : ∀ i,∑ g∈D,p i g=1) :
    (∀ g∈D,0≤mixtureLaw w p g) ∧ (∑ g∈D,mixtureLaw w p g)=1 := by
  classical
  refine ⟨fun g hg => Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hp i g hg)),?_⟩
  unfold mixtureLaw
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hp1,mul_one]
  exact hw1

/-- The marginal KL cost of mixing posteriors is at most their weighted
local KL cost plus the KL cost of their new mixture weights. -/
theorem mixture_kl_bound {I : Type u} {G : Type v} [Fintype I] (D : Finset G)
    (w a : I→ℝ) (p q : I→G→ℝ)
    (hw : ∀ i,0≤w i) (ha : ∀ i,0≤a i)
    (hweight : ∀ i,0<a i → 0<w i)
    (hp : ∀ i,∀ g∈D,0≤p i g) (hq : ∀ i,∀ g∈D,0≤q i g)
    (hq1 : ∀ i,∑ g∈D,q i g=1)
    (hs : ∀ i,∀ g∈D,0<q i g → 0<p i g) :
    (∑ g∈D,mixtureLaw a q g*Real.log (mixtureLaw a q g/mixtureLaw w p g))≤
      (∑ i,a i*Real.log (a i/w i))+
      ∑ i,a i*(∑ g∈D,q i g*Real.log (q i g/p i g)) := by
  classical
  have hpt (i : I) (g : G) (hg : g∈D) :
      (a i*q i g)*Real.log ((a i*q i g)/(w i*p i g))=
      q i g*(a i*Real.log (a i/w i))+a i*(q i g*Real.log (q i g/p i g)) := by
    rcases (ha i).eq_or_lt with he | hai
    · simp [← he]
    rcases (hq i g hg).eq_or_lt with he | hqi
    · simp [← he]
    have hwi := hweight i hai
    have hpi := hs i g hg hqi
    rw [Real.log_div (mul_ne_zero hai.ne' hqi.ne') (mul_ne_zero hwi.ne' hpi.ne'),
      Real.log_mul hai.ne' hqi.ne',Real.log_mul hwi.ne' hpi.ne',
      Real.log_div hai.ne' hwi.ne',Real.log_div hqi.ne' hpi.ne']
    ring
  have hbound (g : G) (hg : g∈D) :
      mixtureLaw a q g*Real.log (mixtureLaw a q g/mixtureLaw w p g)≤
        ∑ i,(a i*q i g)*Real.log ((a i*q i g)/(w i*p i g)) := by
    apply finite_log_sum Finset.univ
    · intro i _; exact mul_nonneg (ha i) (hq i g hg)
    · intro i _; exact mul_nonneg (hw i) (hp i g hg)
    · intro i _ h
      have ha' : 0<a i := by
        by_contra! hn
        have hz : a i=0 := le_antisymm hn (ha i)
        simp [hz] at h
      have hq' : 0<q i g := by
        by_contra! hn
        have hz : q i g=0 := le_antisymm hn (hq i g hg)
        simp [hz] at h
      exact mul_pos (hweight i ha') (hs i g hg hq')
  calc
    _ ≤ ∑ g∈D,∑ i,(a i*q i g)*Real.log ((a i*q i g)/(w i*p i g)) :=
      Finset.sum_le_sum hbound
    _ = ∑ i,∑ g∈D,(a i*q i g)*Real.log ((a i*q i g)/(w i*p i g)) := by rw [Finset.sum_comm]
    _ = ∑ i,(a i*Real.log (a i/w i)+a i*(∑ g∈D,q i g*Real.log (q i g/p i g))) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ g∈D,(q i g*(a i*Real.log (a i/w i))+a i*(q i g*Real.log (q i g/p i g))) :=
          Finset.sum_congr rfl (fun g hg => hpt i g hg)
        _ = _ := by
          rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hq1,one_mul]
    _ = _ := by rw [Finset.sum_add_distrib]

/-- Only the mixed posterior must have high correctness on every example;
no single component is required to be a weak learner for the full sample. -/
theorem priorWeakLaw_of_distributed_posteriors {I : Type v} [Fintype I]
    (D : Finset (X→Bool)) (S : Sample X) (w a : I→ℝ)
    (p q : I→(X→Bool)→ℝ) (B : ℕ)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (ha : ∀ i,0≤a i) (ha1 : ∑ i,a i=1)
    (hweight : ∀ i,0<a i → 0<w i)
    (hp : ∀ i,∀ g∈D,0≤p i g) (hp1 : ∀ i,∑ g∈D,p i g=1)
    (hq : ∀ i,∀ g∈D,0≤q i g) (hq1 : ∀ i,∑ g∈D,q i g=1)
    (hs : ∀ i,∀ g∈D,0<q i g → 0<p i g)
    (hgood : ∀ z∈S,3≤4*(∑ i,a i*(∑ g∈D.filter (fun g => g z.1=z.2),q i g)))
    (hkl : (∑ i,a i*Real.log (a i/w i))+
      ∑ i,a i*(∑ g∈D,q i g*Real.log (q i g/p i g))≤(B:ℝ)*Real.log 2) :
    PriorWeakLaw D S (mixtureLaw w p) B := by
  classical
  obtain ⟨hp',hp1'⟩ := mixture_normal D w p hw hw1 hp hp1
  obtain ⟨hq',hq1'⟩ := mixture_normal D a q ha ha1 hq hq1
  refine ⟨hp',hp1',mixtureLaw a q,hq',hq1',?_,?_,?_⟩
  · intro g hg hpos
    have hex : ∃ i,0<a i*q i g := by
      by_contra! hn
      have hsum := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => hn i)
      exact (not_lt_of_ge hsum) hpos
    obtain ⟨i,hi⟩ := hex
    have ha' : 0<a i := by
      by_contra! hn
      have hz : a i=0 := le_antisymm hn (ha i)
      simp [hz] at hi
    have hq' : 0<q i g := by
      by_contra! hn
      have hz : q i g=0 := le_antisymm hn (hq i g hg)
      simp [hz] at hi
    have hh : w i*p i g≤mixtureLaw w p g :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hp j g hg)) (Finset.mem_univ i)
    exact (mul_pos (hweight i ha') (hs i g hg hq')).trans_le hh
  · intro z hz
    unfold mixtureLaw
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact hgood z hz
  · exact (mixture_kl_bound D w a p q hw ha hweight hp hq hq1 hs).trans hkl

#print axioms finite_log_sum
#print axioms mixture_kl_bound
#print axioms priorWeakLaw_of_distributed_posteriors
end SampleCompression.SeedResearch
