import SampleCompressionMassObstruction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The decoder may use a seed-dependent probability prior on its candidate
pool. Correction cost is controlled by the relative entropy of a good law,
not by the number of candidates. All weights and logarithms are real;
the decoder is noncomputable, as allowed in the project model. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u v
variable {X : Type u}

theorem finite_variational_three {α : Type v} (C : Finset α)
    (p q : α → ℝ) (a : α → ℕ)
    (hp : ∀ g∈C, 0≤p g) (hq : ∀ g∈C, 0≤q g)
    (hp1 : ∑ g∈C,p g = 1) (hq1 : ∑ g∈C,q g = 1)
    (hsupp : ∀ g∈C, 0<q g → 0<p g) :
    Real.log 3*(∑ g∈C,q g * (a g : ℝ)) -
      (∑ g∈C,q g * Real.log (q g / p g)) ≤
        Real.log (∑ g∈C,p g * (3:ℝ)^(a g)) := by
  classical
  let Z := ∑ g∈C,p g * (3:ℝ)^(a g)
  have hZ1 : 1≤Z := by
    rw [← hp1]
    apply Finset.sum_le_sum
    intro g hg
    have hh : 1≤(3:ℝ)^(a g) := one_le_pow₀ (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (hp g hg)
  have hZ : 0<Z := by linarith
  have hpoint (g : α) (hg : g∈C) :
      q g * (Real.log 3*(a g : ℝ)-Real.log (q g/p g)-Real.log Z) ≤
        p g*(3:ℝ)^(a g)/Z-q g := by
    by_cases hpos : 0<q g
    · have hp' := hsupp g hg hpos
      have hpow : 0<(3:ℝ)^(a g) := by positivity
      have hratio : 0<(p g*(3:ℝ)^(a g))/(q g*Z) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      calc
        _ = q g * Real.log ((p g*(3:ℝ)^(a g))/(q g*Z)) := by
          rw [Real.log_div (mul_ne_zero hp'.ne' hpow.ne') (mul_ne_zero hpos.ne' hZ.ne'),
            Real.log_mul hp'.ne' hpow.ne',Real.log_mul hpos.ne' hZ.ne',
            Real.log_pow,Real.log_div hpos.ne' hp'.ne']
          ring
        _ ≤ q g * ((p g*(3:ℝ)^(a g))/(q g*Z)-1) :=
          mul_le_mul_of_nonneg_left hlog hpos.le
        _ = _ := by field_simp
    · have hzero : q g=0 := le_antisymm (le_of_not_gt hpos) (hq g hg)
      rw [hzero]
      simp only [zero_mul,sub_zero]
      exact div_nonneg (mul_nonneg (hp g hg) (by positivity)) hZ.le
  have hsum := Finset.sum_le_sum (s := C) (fun g hg => hpoint g hg)
  have hleft :
      (∑ g∈C,q g * (Real.log 3*(a g : ℝ)-Real.log (q g/p g)-Real.log Z)) =
        Real.log 3*(∑ g∈C,q g*(a g : ℝ)) -
          (∑ g∈C,q g*Real.log (q g/p g)) - Real.log Z := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hq1,one_mul]
    rw [Finset.mul_sum]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    ring
  have hright : (∑ g∈C,(p g*(3:ℝ)^(a g)/Z-q g))=0 := by
    rw [Finset.sum_sub_distrib,hq1]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    change Z*Z⁻¹-1=0
    rw [← div_eq_mul_inv,div_self hZ.ne',sub_self]
  rw [hleft,hright] at hsum
  exact sub_nonpos.mp hsum

noncomputable def priorWeight (p : (X → Bool) → ℝ) (g : X → Bool) (T : Sample X) : ℝ :=
  p g * (3:ℝ)^(correctPoints g T).card

noncomputable def priorTotal (C : Finset (X → Bool)) (p : (X → Bool) → ℝ) (T : Sample X) : ℝ :=
  ∑ g∈C,priorWeight p g T

noncomputable def priorVotes (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (T : Sample X) (x : X) (b : Bool) : ℝ :=
  by classical exact ∑ g∈C.filter (fun g => g x=b),priorWeight p g T

noncomputable def priorMajority (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (T : Sample X) (x : X) : Bool :=
  by classical exact decide (priorVotes C p T x false≤priorVotes C p T x true)

lemma priorVotes_sum (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (T : Sample X) (x : X) :
    priorVotes C p T x false + priorVotes C p T x true = priorTotal C p T := by
  classical
  have he : C.filter (fun g => ¬ g x=false)=C.filter (fun g => g x=true) := by
    ext g
    cases h : g x <;> simp [h]
  have h := Finset.sum_filter_add_sum_filter_not C (fun g => g x=false) (fun g => priorWeight p g T)
  rw [he] at h
  exact h

lemma priorTotal_insert (C : Finset (X → Bool)) (p : (X → Bool) → ℝ) (T : Sample X)
    (x : X) (b : Bool) [DecidableEq (X × Bool)] (hn : (x,b)∉T) :
    priorTotal C p (insert (x,b) T)=priorTotal C p T+2*priorVotes C p T x b := by
  classical
  have he (g : X → Bool) : priorWeight p g (insert (x,b) T) =
      priorWeight p g T+(if g x=b then 2*priorWeight p g T else 0) := by
    by_cases h : g x=b
    · have hc : correctPoints g (insert (x,b) T)=insert (x,b) (correctPoints g T) := by
        unfold correctPoints
        rw [Finset.filter_insert,ite_eq_left h]
      have hnot : (x,b)∉correctPoints g T := fun hp => hn (Finset.mem_filter.mp hp).1
      rw [priorWeight,hc,Finset.card_insert_of_notMem hnot,pow_succ,
        ite_eq_left h,priorWeight]
      ring
    · have hc : correctPoints g (insert (x,b) T)=correctPoints g T := by
        unfold correctPoints
        rw [Finset.filter_insert,ite_eq_right h]
      simp [priorWeight,hc,h]
  unfold priorTotal priorVotes
  simp only [he,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : g x=b <;> simp [h]

lemma prior_mistake (C : Finset (X → Bool)) (p : (X → Bool) → ℝ) (T : Sample X)
    (x : X) (b : Bool) [DecidableEq (X × Bool)] (hn : (x,b)∉T)
    (hm : priorMajority C p T x≠b) :
    priorTotal C p (insert (x,b) T)≤2*priorTotal C p T := by
  rw [priorTotal_insert C p T x b hn]
  have hsum := priorVotes_sum C p T x
  cases b <;> simp [priorMajority] at hm <;> linarith

lemma prior_extend [DecidableEq X] (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (S : Sample X) (n : ℕ) (T : Sample X) (hTS : T⊆S) (hn : S.card-T.card≤n)
    (hW : priorTotal C p T≤(2:ℝ)^T.card) :
    ∃ U : Sample X, U⊆S ∧ Fits (priorMajority C p U) (S \ U) ∧
      priorTotal C p U≤(2:ℝ)^U.card := by
  classical
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases hf : Fits (priorMajority C p T) (S \ T)
    · exact ⟨T,hTS,hf,hW⟩
    · simp only [Fits,not_forall] at hf
      obtain ⟨x,b,hp,he⟩ := hf
      obtain ⟨hpS,hpT⟩ := Finset.mem_sdiff.mp hp
      let T' := insert (x,b) T
      have hT' : T'⊆S := Finset.insert_subset_iff.mpr ⟨hpS,hTS⟩
      have hcard : T'.card=T.card+1 := Finset.card_insert_of_notMem hpT
      have hlt : S.card-T'.card<n := by
        have hh := Finset.card_le_card hT'
        omega
      have hmist := prior_mistake C p T x b hpT he
      have hW' : priorTotal C p T'≤(2:ℝ)^T'.card := calc
        _ ≤ 2*priorTotal C p T := hmist
        _ ≤ 2*(2:ℝ)^T.card := mul_le_mul_of_nonneg_left hW (by norm_num)
        _ = _ := by rw [hcard,pow_succ,mul_comm]
      exact ih _ hlt T' hT' le_rfl hW'

/-- Relative entropy is measured in bits via the upper bound B log 2.
The proof law is existential; only p is available to the decoder. -/
def PriorWeakLaw (C : Finset (X → Bool)) (S : Sample X) (p : (X → Bool) → ℝ)
    (B : ℕ) : Prop :=
  (∀ g∈C,0≤p g) ∧ (∑ g∈C,p g)=1 ∧
    ∃ q : (X → Bool) → ℝ, (∀ g∈C,0≤q g) ∧ (∑ g∈C,q g)=1 ∧
      (∀ g∈C,0<q g → 0<p g) ∧
      (∀ z∈S, 3≤4*(∑ g∈C.filter (fun g => g z.1=z.2),q g)) ∧
      (∑ g∈C,q g*Real.log (q g/p g))≤(B:ℝ)*Real.log 2

lemma prior_count_expectation {C : Finset (X → Bool)} {S T : Sample X}
    (q : (X → Bool) → ℝ) (hTS : T⊆S)
    (hgood : ∀ z∈S,3≤4*(∑ g∈C.filter (fun g => g z.1=z.2),q g)) :
    3*(T.card:ℝ)≤4*(∑ g∈C,q g*((correctPoints g T).card:ℝ)) := by
  classical
  have he : (∑ z∈T, ∑ g∈C.filter (fun g => g z.1=z.2),q g) =
      ∑ g∈C,q g*((correctPoints g T).card:ℝ) := by
    calc
      _ = ∑ z∈T,∑ g∈C,if g z.1=z.2 then q g else 0 := by simp only [Finset.sum_filter]
      _ = ∑ g∈C,∑ z∈T,if g z.1=z.2 then q g else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        rw [← Finset.sum_filter]
        simp [correctPoints,mul_comm]
  calc
    _ = ∑ _z∈T,(3:ℝ) := by simp [mul_comm]
    _ ≤ ∑ z∈T,4*(∑ g∈C.filter (fun g => g z.1=z.2),q g) :=
      Finset.sum_le_sum (fun z hz => hgood z (hTS hz))
    _ = _ := by rw [← Finset.mul_sum,he]

theorem prior_count_bound {C : Finset (X → Bool)} {S T : Sample X}
    {p : (X → Bool) → ℝ} {B : ℕ} (h : PriorWeakLaw C S p B)
    (hTS : T⊆S) (hW : priorTotal C p T≤(2:ℝ)^T.card) : T.card≤6*B := by
  classical
  obtain ⟨hp,hp1,q,hq,hq1,hsupp,hgood,hkl⟩ := h
  have hZ : 0<priorTotal C p T := by
    have h1 : 1≤priorTotal C p T := by
      unfold priorTotal priorWeight
      rw [← hp1]
      apply Finset.sum_le_sum
      intro g hg
      have hh : 1≤(3:ℝ)^(correctPoints g T).card := one_le_pow₀ (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (hp g hg)
    linarith
  have hv := finite_variational_three C p q (fun g => (correctPoints g T).card) hp hq hp1 hq1 hsupp
  change _≤Real.log (priorTotal C p T) at hv
  have hl := Real.log_le_log hZ hW
  rw [Real.log_pow] at hl
  have he := prior_count_expectation q hTS hgood
  have hl3 : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
  have he' := mul_le_mul_of_nonneg_left he hl3
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hratio := Real.log_lt_log (show 0<(2:ℝ)^14 by positivity) (show (2:ℝ)^14 < 3^9 by norm_num)
  rw [Real.log_pow,Real.log_pow] at hratio
  norm_num at hratio
  have hgap : Real.log 2 / 6 ≤ (3/4:ℝ)*Real.log 3-Real.log 2 := by linarith
  have hgm := mul_le_mul_of_nonneg_left hgap (show 0≤(T.card:ℝ) by positivity)
  have hcost : (T.card:ℝ)*(Real.log 2/6)≤(B:ℝ)*Real.log 2 := by nlinarith
  have hcast : (T.card:ℝ)≤6*(B:ℝ) := by
    by_contra hh
    push Not at hh
    have hh' := mul_lt_mul_of_pos_right hh hlog2
    nlinarith
  exact_mod_cast hcast

theorem prior_pool_key {H : Set (X → Bool)} {S : Sample X} {C : Finset (X → Bool)}
    {p : (X → Bool) → ℝ} {B : ℕ} (hS : Realizable H S) (h : PriorWeakLaw C S p B) :
    ∃ U : Sample X,U⊆S ∧ U.card≤6*B ∧ Fits (writeKey (priorMajority C p U) U) S := by
  classical
  have hW : priorTotal C p (∅ : Sample X)≤(2:ℝ)^(∅ : Sample X).card := by
    simp [priorTotal,priorWeight,correctPoints,h.2.1]
  obtain ⟨U,hU,hfit,hW⟩ := prior_extend C p S S.card ∅ (Finset.empty_subset _) (by simp) hW
  exact ⟨U,hU,prior_count_bound h hU hW,override_fits hS hU hfit⟩

def PriorSeedPool (H : Set (X → Bool)) (r B : ℕ) : Prop :=
  ∃ (pool : Sample X → Finset (X → Bool)) (p : Sample X → (X → Bool) → ℝ),
    ∀ S, Realizable H S → ∃ K : Sample X,K⊆S ∧ K.card≤r ∧ PriorWeakLaw (pool K) S (p K) B

theorem two_part_of_prior_pool {H : Set (X → Bool)} {r B : ℕ}
    (h : PriorSeedPool H r B) : TwoPartCompressible H (r+6*B) := by
  classical
  obtain ⟨pool,p,hpool⟩ := h
  let dec (Q : Sample X × Sample X) := writeKey (priorMajority (pool Q.1) (p Q.1) Q.2) Q.2
  have pick : ∀ S, Realizable H S → ∃ Q : Sample X × Sample X,
      Q.1⊆S ∧ Q.2⊆S ∧ Q.1.card+Q.2.card≤r+6*B ∧ Fits (dec Q) S := by
    intro S hs
    obtain ⟨K,hK,hKr,hlaw⟩ := hpool S hs
    obtain ⟨U,hU,hUc,hfit⟩ := prior_pool_key hs hlaw
    exact ⟨(K,U),hK,hU,Nat.add_le_add hKr hUc,hfit⟩
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else (∅,∅),dec,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

theorem compressible_of_prior_pool {H : Set (X → Bool)} {r B : ℕ}
    (h : PriorSeedPool H r B) : Compressible H (15*(r+6*B)+3) := by
  have hc := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (twoPart_side (two_part_of_prior_pool h))
  exact compressible_mono hc (by omega)

/-- The same finite reduction as before, but with an entropy radius instead
of a cardinality bound. The remaining uniform construction is not assumed. -/
def FinitePriorConstruction : Prop :=
  ∃ a b : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0<d → VCAtMost H d → PriorSeedPool H (a*d) (b*d)

theorem linear_of_finite_prior (h : FinitePriorConstruction.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨a,b,hab⟩ := h
  apply SampleCompression.Compactness.linear_iff_finite.mpr
  refine ⟨15*a+90*b+3,?_⟩
  intro X hX H d hd
  by_cases hz : d=0
  · subst d
    simpa using compress_zero hd
  have hp := Nat.pos_of_ne_zero hz
  apply compressible_mono (compressible_of_prior_pool (hab X hX H d hp hd))
  calc
    15*(a*d+6*(b*d))+3 ≤ 15*(a*d+6*(b*d))+3*d := by omega
    _ = (15*a+90*b+3)*d := by ring

theorem finite_prior_of_linear (h : LinearSampleCompression.{u}) : FinitePriorConstruction.{u} := by
  classical
  obtain ⟨a,ha⟩ := h
  refine ⟨a,0,?_⟩
  intro X hX H d hp hd
  obtain ⟨enc,dec,hok⟩ := ha X H d hd
  refine ⟨fun K => {dec K},fun _ _ => 1,?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok S hs
  refine ⟨enc S,hsub,hcard,?_,by simp,fun _ => 1,?_,by simp,?_,?_,?_⟩
  · intro g hg
    norm_num
  · intro g hg
    norm_num
  · intro g hg hh
    norm_num
  · intro z hz
    have he : ({dec (enc S)} : Finset (X → Bool)).filter (fun g => g z.1=z.2) = {dec (enc S)} := by
      apply Finset.filter_eq_self.mpr
      intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact hfit z.1 z.2 hz
    rw [he]
    norm_num
  · simp

theorem finite_prior_iff_linear : FinitePriorConstruction.{u} ↔ LinearSampleCompression.{u} :=
  ⟨linear_of_finite_prior,finite_prior_of_linear⟩

#print axioms finite_prior_iff_linear
#print axioms finite_variational_three
#print axioms prior_count_bound
#print axioms compressible_of_prior_pool
end SampleCompression.SeedResearch
