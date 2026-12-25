import SampleCompressionFreePriorGap

/-! A mixture of seed-dependent priors pays only the logarithm of the
number of components, even when each component has its own nonzero KL
radius and a different candidate family. This supplies a structural
decomposition interface for the linear conjecture. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem priorWeakLaw_dominated_extension {C D : Finset (X → Bool)} {S : Sample X}
    {p p' : (X → Bool) → ℝ} {B L : ℕ} (h : PriorWeakLaw C S p B)
    (hCD : C⊆D)
    (hp' : ∀ g∈D,0≤p' g) (hp'1 : ∑ g∈D,p' g=1)
    (hdom : ∀ g∈C,p g≤(2:ℝ)^L*p' g) :
    PriorWeakLaw D S p' (B+L) := by
  classical
  obtain ⟨hp,hp1,q,hq,hq1,hsupp,hgood,hkl⟩ := h
  let q' (g : X → Bool) := if g∈C then q g else 0
  have hq' : ∀ g∈D,0≤q' g := by
    intro g hg
    by_cases hgc : g∈C <;> simp [q',hgc,hq]
  have hsum (F : Finset (X → Bool)) : (∑ g∈F,q' g)=∑ g∈F∩C,q g := by
    simp [q']
  have htotal : (∑ g∈D,q' g)=1 := by rw [hsum,Finset.inter_eq_right.mpr hCD,hq1]
  have hsupp' : ∀ g∈D,0<q' g → 0<p' g := by
    intro g hg hpos
    have hgc : g∈C := by by_contra hn; simp [q',hn] at hpos
    have hqpos : 0<q g := by simpa [q',hgc] using hpos
    have hpp := hsupp g hgc hqpos
    by_contra hn
    push Not at hn
    have hz := le_antisymm hn (hp' g hg)
    have hh := hdom g hgc
    rw [hz,mul_zero] at hh
    linarith
  refine ⟨hp',hp'1,q',hq',htotal,hsupp',?_,?_⟩
  · intro z hz
    rw [hsum]
    have he : D.filter (fun g => g z.1=z.2) ∩ C = C.filter (fun g => g z.1=z.2) := by
      ext g
      simp only [Finset.mem_inter,Finset.mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hCD h.1,h.2⟩,h.1⟩⟩
    rw [he]
    exact hgood z hz
  · let term (g : X → Bool) := q g*Real.log (q g/p g)+q g*((L:ℝ)*Real.log 2)
    have hpt (g : X → Bool) (hg : g∈D) :
        q' g*Real.log (q' g/p' g) ≤ (if g∈C then term g else 0) := by
      by_cases hgc : g∈C
      · simp only [q',hgc,ite_true,term]
        by_cases hpos : 0<q g
        · have hp0 := hsupp g hgc hpos
          have hp0' := hsupp' g hg (by simpa [q',hgc] using hpos)
          have hlog := Real.log_le_log hp0 (hdom g hgc)
          rw [Real.log_mul (pow_ne_zero _ (by norm_num : (2:ℝ)≠0)) hp0'.ne',Real.log_pow] at hlog
          rw [Real.log_div hpos.ne' hp0'.ne',Real.log_div hpos.ne' hp0.ne']
          have hh := mul_le_mul_of_nonneg_left hlog (hq g hgc)
          nlinarith
        · have hz := le_antisymm (le_of_not_gt hpos) (hq g hgc)
          simp [hz]
      · simp [q',hgc]
    calc
      _ ≤ ∑ g∈D,if g∈C then term g else 0 := Finset.sum_le_sum (fun g hg => hpt g hg)
      _ = ∑ g∈C,term g := by
        rw [← Finset.sum_filter]
        have he : D.filter (fun g => g∈C)=C := by
          ext g
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2,fun h => ⟨hCD h,h⟩⟩
        rw [he]
      _ = (∑ g∈C,q g*Real.log (q g/p g))+(L:ℝ)*Real.log 2 := by
        simp only [term,Finset.sum_add_distrib,← Finset.sum_mul,hq1,one_mul]
      _ ≤ _ := by push_cast; linarith

def NormalPrior (C : Finset (X → Bool)) (p : (X → Bool) → ℝ) : Prop :=
  (∀ g∈C,0≤p g) ∧ (∑ g∈C,p g)=1

/-- The pool definition only requires normalization at successful keys.
It can be made total by choosing a harmless singleton at unused keys. -/
theorem normal_prior_seed_pool {H : Set (X → Bool)} {r B : ℕ} (h : PriorSeedPool H r B) :
    ∃ (pool : Sample X → Finset (X → Bool)) (p : Sample X → (X → Bool) → ℝ),
      (∀ K, NormalPrior (pool K) (p K)) ∧
      ∀ S, Realizable H S → ∃ K : Sample X,K⊆S ∧ K.card≤r ∧ PriorWeakLaw (pool K) S (p K) B := by
  classical
  obtain ⟨pool,p,hpool⟩ := h
  let pool' (K : Sample X) := if NormalPrior (pool K) (p K) then pool K else {fun _ : X => false}
  let p' (K : Sample X) := if NormalPrior (pool K) (p K) then p K else fun _ => 1
  refine ⟨pool',p',?_,?_⟩
  · intro K
    by_cases hK : NormalPrior (pool K) (p K)
    · simpa only [pool',p',ite_eq_left hK] using hK
    · simp only [pool',p',ite_eq_right hK]
      exact ⟨fun _ _ => by norm_num,by simp⟩
  · intro S hs
    obtain ⟨K,hKS,hKc,hlaw⟩ := hpool S hs
    have hK : NormalPrior (pool K) (p K) := ⟨hlaw.1,hlaw.2.1⟩
    exact ⟨K,hKS,hKc,by simpa only [pool',p',ite_eq_left hK] using hlaw⟩

/-- Union of m classes, each with seed budget r and KL radius B, has seed
budget r and radius B+L when m≤2^L. The component identity is not sent. -/
theorem prior_seed_pool_iUnion {m r B L : ℕ} (hm : 0<m) (hL : m≤2^L)
    (H : Fin m → Set (X → Bool)) (h : ∀ i,PriorSeedPool (H i) r B) :
    PriorSeedPool (⋃ i,H i) r (B+L) := by
  classical
  choose pool p hnorm hcover using fun i => normal_prior_seed_pool (h i)
  let C (K : Sample X) := Finset.univ.biUnion (fun i => pool i K)
  let mass (i : Fin m) (K : Sample X) (g : X → Bool) :=
    if g∈pool i K then p i K g else 0
  let prior (K : Sample X) (g : X → Bool) := (∑ i : Fin m,mass i K g)/(m:ℝ)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hsub (i : Fin m) (K : Sample X) : pool i K⊆C K :=
    fun g hg => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩
  have hmass (i : Fin m) (K : Sample X) (g : X → Bool) : 0≤mass i K g := by
    by_cases hg : g∈pool i K
    · simpa only [mass,ite_eq_left hg] using (hnorm i K).1 g hg
    · simp [mass,hg]
  have hprior (K : Sample X) (g : X → Bool) : 0≤prior K g :=
    div_nonneg (Finset.sum_nonneg (fun i _ => hmass i K g)) hm'.le
  have hmass1 (i : Fin m) (K : Sample X) : ∑ g∈C K,mass i K g=1 := by
    unfold mass
    rw [← Finset.sum_filter]
    have he : (C K).filter (fun g => g∈pool i K)=pool i K := by
      ext g
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hsub i K h,h⟩⟩
    rw [he]
    exact (hnorm i K).2
  have hprior1 (K : Sample X) : ∑ g∈C K,prior K g=1 := by
    unfold prior
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [hmass1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [← div_eq_mul_inv,div_self hm'.ne']
  refine ⟨C,prior,?_⟩
  intro S hs
  obtain ⟨target,ht,hfit⟩ := hs
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
  obtain ⟨K,hKS,hKc,hlaw⟩ := hcover i S ⟨target,hi,hfit⟩
  refine ⟨K,hKS,hKc,priorWeakLaw_dominated_extension hlaw (hsub i K)
    (fun g _ => hprior K g) (hprior1 K) ?_⟩
  intro g hg
  have hsingle : mass i K g≤∑ j : Fin m,mass j K g :=
    Finset.single_le_sum (fun j _ => hmass j K g) (Finset.mem_univ i)
  have hmul : (m:ℝ)*prior K g=(∑ j : Fin m,mass j K g) := by
    dsimp [prior]
    field_simp
  have hL' : (m:ℝ)≤(2:ℝ)^L := by exact_mod_cast hL
  have hle : mass i K g≤(2:ℝ)^L*prior K g := calc
    _ ≤ ∑ j : Fin m,mass j K g := hsingle
    _ = (m:ℝ)*prior K g := hmul.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hL' (hprior K g)
  simpa only [mass,ite_eq_left hg] using hle

/-- A concrete sufficient decomposition target: exponentially many structured
subclasses are allowed, with linear seed and KL budgets in each component. -/
def FinitePriorDecomposition : Prop :=
  ∃ a b c : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0<d → VCAtMost H d →
    ∃ m : ℕ, 0<m ∧ m≤2^(c*d) ∧ ∃ F : Fin m → Set (X → Bool),
      H=(⋃ i,F i) ∧ ∀ i,PriorSeedPool (F i) (a*d) (b*d)

theorem finite_prior_of_decomposition (h : FinitePriorDecomposition.{u}) :
    FinitePriorConstruction.{u} := by
  obtain ⟨a,b,c,habc⟩ := h
  refine ⟨a,b+c,?_⟩
  intro X hX H d hd hvc
  obtain ⟨m,hm,hmc,F,hF,hp⟩ := habc X hX H d hd hvc
  rw [hF,Nat.add_mul]
  exact prior_seed_pool_iUnion hm hmc F hp

theorem linear_of_prior_decomposition (h : FinitePriorDecomposition.{u}) :
    LinearSampleCompression.{u} :=
  linear_of_finite_prior (finite_prior_of_decomposition h)

#print axioms linear_of_prior_decomposition
#print axioms priorWeakLaw_dominated_extension
#print axioms normal_prior_seed_pool
#print axioms prior_seed_pool_iUnion
end SampleCompression.SeedResearch
