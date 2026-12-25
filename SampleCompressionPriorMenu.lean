import SampleCompressionPriorLaw

/-! A fixed menu of priors can be mixed without paying for the support
size of any component. Pointwise domination gives an exact KL certificate.
The exponential-support example even has a zero-radius prior on its
all-negative sample. This does not solve the uniform prior construction. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem priorWeakLaw_of_domination {C : Finset (X → Bool)} {S : Sample X}
    (p q : (X → Bool) → ℝ) {B : ℕ}
    (hp : ∀ g∈C,0≤p g) (hp1 : ∑ g∈C,p g=1)
    (hq : ∀ g∈C,0≤q g) (hq1 : ∑ g∈C,q g=1)
    (hgood : ∀ z∈S,3≤4*(∑ g∈C.filter (fun g => g z.1=z.2),q g))
    (hdom : ∀ g∈C,q g≤(2:ℝ)^B*p g) :
    PriorWeakLaw C S p B := by
  classical
  have hsupp (g : X → Bool) (hg : g∈C) (hpos : 0<q g) : 0<p g := by
    by_contra hn
    push Not at hn
    have hz := le_antisymm hn (hp g hg)
    have hd := hdom g hg
    rw [hz,mul_zero] at hd
    linarith
  refine ⟨hp,hp1,q,hq,hq1,hsupp,hgood,?_⟩
  have hkl (g : X → Bool) (hg : g∈C) :
      q g*Real.log (q g/p g)≤q g*((B:ℝ)*Real.log 2) := by
    by_cases hpos : 0<q g
    · have hp' := hsupp g hg hpos
      have hratio : q g/p g≤(2:ℝ)^B := (div_le_iff₀ hp').mpr (hdom g hg)
      have hh := Real.log_le_log (div_pos hpos hp') hratio
      rw [Real.log_pow] at hh
      exact mul_le_mul_of_nonneg_left hh (hq g hg)
    · have hz := le_antisymm (le_of_not_gt hpos) (hq g hg)
      simp [hz]
  calc
    _ ≤ ∑ g∈C,q g*((B:ℝ)*Real.log 2) := Finset.sum_le_sum (fun g hg => hkl g hg)
    _ = _ := by rw [← Finset.sum_mul,hq1,one_mul]

/-- A good component from an equally weighted fixed menu of m probability
laws has KL at most B bits whenever m≤2^B. No component ID is transmitted. -/
theorem priorWeakLaw_of_menu {C : Finset (X → Bool)} {S : Sample X}
    {m B : ℕ} (hm : 0<m) (hB : m≤2^B)
    (laws : Fin m → (X → Bool) → ℝ)
    (hn : ∀ i g, g∈C → 0≤laws i g)
    (ht : ∀ i, ∑ g∈C,laws i g=1)
    (i : Fin m)
    (hgood : ∀ z∈S,3≤4*(∑ g∈C.filter (fun g => g z.1=z.2),laws i g)) :
    PriorWeakLaw C S (fun g => (∑ j : Fin m,laws j g)/(m:ℝ)) B := by
  classical
  let p (g : X → Bool) := (∑ j : Fin m,laws j g)/(m:ℝ)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hp : ∀ g∈C,0≤p g := by
    intro g hg
    exact div_nonneg (Finset.sum_nonneg fun j _ => hn j g hg) hm'.le
  have hp1 : ∑ g∈C,p g=1 := by
    unfold p
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [← div_eq_mul_inv,div_self hm'.ne']
  apply priorWeakLaw_of_domination p (laws i) hp hp1 (hn i) (ht i) hgood
  intro g hg
  have hsingle : laws i g≤∑ j : Fin m,laws j g :=
    Finset.single_le_sum (fun j _ => hn j g hg) (Finset.mem_univ i)
  have hmul : (m:ℝ)*p g=(∑ j : Fin m,laws j g) := by
    dsimp [p]
    field_simp
  have hB' : (m:ℝ)≤(2:ℝ)^B := by exact_mod_cast hB
  exact hsingle.trans (by rw [← hmul]; exact mul_le_mul_of_nonneg_right hB' (hp g hg))

theorem priorWeakLaw_uniform_zero {C : Finset (X → Bool)} {S : Sample X}
    (hc : 0<C.card)
    (hgood : ∀ z∈S,3*C.card≤4*(C.filter (fun g => g z.1=z.2)).card) :
    PriorWeakLaw C S (fun _ => 1/(C.card:ℝ)) 0 := by
  classical
  let p (_ : X → Bool) := 1/(C.card:ℝ)
  have hcard : 0<(C.card:ℝ) := by exact_mod_cast hc
  have hp : ∀ g∈C,0≤p g := fun _ _ => div_nonneg (by norm_num) hcard.le
  have hp1 : ∑ g∈C,p g=1 := by
    simp only [p,Finset.sum_const,nsmul_eq_mul]
    field_simp
  apply priorWeakLaw_of_domination p p hp hp1 hp hp1
  · intro z hz
    have hh : 3*(C.card:ℝ)≤4*((C.filter (fun g => g z.1=z.2)).card:ℝ) := by
      exact_mod_cast hgood z hz
    simp only [p,Finset.sum_const,nsmul_eq_mul]
    have he : (C.card:ℝ) * (4*(((C.filter (fun g => g z.1=z.2)).card:ℝ)*(1/(C.card:ℝ)))) =
        4*((C.filter (fun g => g z.1=z.2)).card:ℝ) := by field_simp
    by_contra hbad
    push Not at hbad
    have hlt := mul_lt_mul_of_pos_left hbad hcard
    rw [he] at hlt
    linarith
  · intro g _
    simp

theorem massRows_prior_zero {n s : ℕ} (hs : 0<s) (hn : 0<n) (hlarge : 8*s≤2*n) :
    let C := Finset.univ.image (@massRow n s)
    PriorWeakLaw C (massNeg n s) (fun _ => 1/(C.card:ℝ)) 0 := by
  classical
  dsimp only
  let C := Finset.univ.image (@massRow n s)
  have hinj : Function.Injective (@massRow n s) := by
    intro i j he
    by_contra hne
    have h := congrArg (fun f : MassPoint n s → Bool => f (massSingleton hs i)) he
    simp [massRow,massSingleton,Ne.symm hne] at h
  have hc : C.card=2*n := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]
  apply priorWeakLaw_uniform_zero (show 0<C.card by omega)
  intro p hp
  have hb : p.2=false := by
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hp
    exact (Prod.mk.inj he).2.symm
  have hsub : C.filter (fun g => g p.1≠p.2)⊆p.1.val.image (@massRow n s) := by
    intro g hg
    obtain ⟨hgC,hbad⟩ := Finset.mem_filter.mp hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
    exact Finset.mem_image.mpr ⟨i,by simpa [massRow,hb] using hbad,rfl⟩
  have hbad : (C.filter (fun g => g p.1≠p.2)).card≤s :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans p.1.property)
  have hsum : (C.filter (fun g => g p.1=p.2)).card+
      (C.filter (fun g => g p.1≠p.2)).card=C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1=p.2)
  change 3*C.card≤4*(C.filter (fun g => g p.1=p.2)).card
  omega

/-- For the very sample in the exponential-support example, an explicit
uniform prior over the full row family has radius zero. No correction labels
are needed on that sample. This is a sample-specific result, not a claim
that the same prior works at radius zero on all realizable samples. -/
theorem massRows_prior_predicts {n s : ℕ} (hs : 0<s) (hn : 0<n) (hlarge : 8*s≤2*n) :
    let C := Finset.univ.image (@massRow n s)
    let p : (MassPoint n s → Bool) → ℝ := fun _ => 1/(C.card:ℝ)
    Fits (priorMajority C p ∅) (massNeg n s) := by
  classical
  dsimp only
  have hS : Realizable (massClass n s) (massNeg n s) := by
    refine ⟨fun _ => false,⟨none,rfl⟩,?_⟩
    intro x b hp
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hp
    exact (Prod.mk.inj he).2
  obtain ⟨U,hU,hUc,hfit⟩ := prior_pool_key hS (massRows_prior_zero hs hn hlarge)
  have hzero : U.card=0 := by omega
  have hEmpty := Finset.card_eq_zero.mp hzero
  subst U
  intro x b hp
  simpa [writeKey] using hfit x b hp

/-- A finite KL budget requires the fixed prior itself to assign nonnegligible
mass to the correct rows at every sample point. This necessary condition is
useful for refuting a proposed prior, even when arbitrary weak laws exist. -/
theorem prior_good_mass_lower {C : Finset (X → Bool)} {S : Sample X}
    {p : (X → Bool) → ℝ} {B : ℕ} (h : PriorWeakLaw C S p B)
    (z : X × Bool) (hz : z∈S) :
    1 < (3:ℝ)^(B+2)*(∑ g∈C.filter (fun g => g z.1=z.2),p g) := by
  classical
  obtain ⟨hp,hp1,q,hq,hq1,hsupp,hgood,hkl⟩ := h
  by_contra hbad
  push Not at hbad
  let a (g : X → Bool) : ℕ := if g z.1=z.2 then B+2 else 0
  have hscore : (∑ g∈C,q g*(a g:ℝ)) =
      (B+2:ℝ)*(∑ g∈C.filter (fun g => g z.1=z.2),q g) := by
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases he : g z.1=z.2 <;> simp [a,he,mul_comm]
  have hZ : (∑ g∈C,p g*(3:ℝ)^(a g))≤2 := by
    have hsum :
        (∑ g∈C,p g*(3:ℝ)^(a g)) =
          (∑ g∈C,p g) + ((3:ℝ)^(B+2)-1)*(∑ g∈C.filter (fun g => g z.1=z.2),p g) := by
      rw [Finset.mul_sum,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      by_cases he : g z.1=z.2
      · simp [a,he]
        ring
      · simp [a,he]
    have hpos : 0≤∑ g∈C.filter (fun g => g z.1=z.2),p g :=
      Finset.sum_nonneg (fun g hg => hp g (Finset.mem_filter.mp hg).1)
    rw [hsum,hp1]
    nlinarith
  have hZpos : 0<∑ g∈C,p g*(3:ℝ)^(a g) := by
    have hZ1 : 1≤∑ g∈C,p g*(3:ℝ)^(a g) := by
      rw [← hp1]
      apply Finset.sum_le_sum
      intro g hg
      have he : 1≤(3:ℝ)^(a g) := one_le_pow₀ (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (hp g hg)
    linarith
  have hv := finite_variational_three C p q a hp hq hp1 hq1 hsupp
  rw [hscore] at hv
  have hlog := Real.log_le_log hZpos hZ
  have hqg := hgood z hz
  have hbase : (3/4:ℝ)≤∑ g∈C.filter (fun g => g z.1=z.2),q g := by linarith
  have hs : (3/4:ℝ)*(B+2:ℝ)≤(B+2:ℝ)*(∑ g∈C.filter (fun g => g z.1=z.2),q g) := by
    have hh := mul_le_mul_of_nonneg_right hbase (show 0≤(B:ℝ)+2 by positivity)
    simpa only [mul_comm] using hh
  have hl3 : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hs hl3
  have hratio := Real.log_lt_log (show 0<(2:ℝ)^4 by positivity) (show (2:ℝ)^4<3^3 by norm_num)
  rw [Real.log_pow,Real.log_pow] at hratio
  norm_num at hratio
  have hgap : Real.log 2 < (3/4:ℝ)*Real.log 3 := by linarith
  have h0 : 0<(B+2:ℝ) := by positivity
  have hg := mul_lt_mul_of_pos_right hgap h0
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

#print axioms prior_good_mass_lower
#print axioms priorWeakLaw_of_domination
#print axioms priorWeakLaw_of_menu
#print axioms massRows_prior_predicts
end SampleCompression.SeedResearch
