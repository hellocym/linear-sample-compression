import SampleCompressionEntropySlackObstruction

/-! A common dual price vector can be approximately preserved by a short
sample of its columns. This transfers its entropy bound to laws agreeing
on that sample, without paying a further error-slack restriction.

The existence of a single common price is an additional hypothesis; it
is not implied merely by having separate prices for individual tables. -/
namespace SampleCompression.SeedResearch
universe u v
open scoped BigOperators

noncomputable def meanCost {I : Type u} [Fintype I] (p c : I → ℝ) : ℝ :=
  ∑ i,p i*c i

theorem meanCost_le_add {I : Type u} [Fintype I] {p c c' : I → ℝ} {η : ℝ}
    (hp : ∀ i,0≤p i) (hp1 : (∑ i,p i)=1) (hc : ∀ i,c i≤c' i+η) :
    meanCost p c≤meanCost p c'+η := by
  unfold meanCost
  calc
    _ ≤ ∑ i,p i*(c' i+η) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i) (hp i))
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp1,one_mul]

theorem approximate_price_transfer {I : Type u} [Fintype I]
    {p q c c' : I → ℝ} {η : ℝ}
    (hp : ∀ i,0≤p i) (hp1 : (∑ i,p i)=1)
    (hq : ∀ i,0≤q i) (hq1 : (∑ i,q i)=1)
    (happrox : ∀ i,|c i-c' i|≤η) (heq : meanCost p c'=meanCost q c') :
    meanCost p c-meanCost q c≤2*η := by
  have h₁ := meanCost_le_add (c:=c) (c':=c') (η:=η) hp hp1 (fun i => by linarith only [(abs_le.mp (happrox i)).2])
  have h₂ := meanCost_le_add (c:=c') (c':=c) (η:=η) hq hq1 (fun i => by linarith only [(abs_le.mp (happrox i)).1])
  linarith

noncomputable def priceCost {I : Type u} {X : Type v} [Fintype X]
    (price : X → ℝ) (err : I → X → ℝ) (i : I) : ℝ := ∑ x,price x*err i x

noncomputable def columnMean {I : Type u} {X : Type v} [Fintype I]
    (p : I → ℝ) (err : I → X → ℝ) (x : X) : ℝ := ∑ i,p i*err i x

theorem mean_price_exchange {I : Type u} {X : Type v} [Fintype I] [Fintype X]
    (p : I → ℝ) (price : X → ℝ) (err : I → X → ℝ) :
    meanCost p (priceCost price err)=∑ x,price x*columnMean p err x := by
  classical
  unfold meanCost priceCost columnMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sparse_price_mean_eq {I : Type u} {X : Type v} [Fintype I] [Fintype X]
    {p q : I → ℝ} (μ : X → ℝ) (err : I → X → ℝ)
    (hmatch : ∀ x,μ x≠0 → columnMean p err x=columnMean q err x) :
    meanCost p (priceCost μ err)=meanCost q (priceCost μ err) := by
  rw [mean_price_exchange,mean_price_exchange]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : μ x=0
  · simp [h]
  · rw [hmatch x h]

/-- If a common linear price bounds all residual entropy objectives, then
a uniformly accurate sparse price approximation makes equality of a few
column marginals sufficient for the same entropy bound, up to 2η. -/
theorem common_price_cap_transfer {I : Type u} {X : Type v} [Fintype I] [Fintype X]
    {p q : I → ℝ} (price μ : X → ℝ) (err : I → X → ℝ) {E Ent η : ℝ}
    (hp : ∀ i,0≤p i) (hp1 : (∑ i,p i)=1)
    (hq : ∀ i,0≤q i) (hq1 : (∑ i,q i)=1)
    (happrox : ∀ i,|priceCost price err i-priceCost μ err i|≤η)
    (hmatch : ∀ x,μ x≠0 → columnMean p err x=columnMean q err x)
    (hcap : Ent≤E+meanCost p (priceCost price err)-meanCost q (priceCost price err)) :
    Ent≤E+2*η := by
  have hh := approximate_price_transfer hp hp1 hq hq1 happrox (sparse_price_mean_eq μ err hmatch)
  linarith

/-- Summing the required price charge over isolated branches proves a
lower bound on the total common price whenever each column charges at
most k branches in total. -/
theorem common_price_mass_lower {I : Type u} {X : Type v} [Fintype I] [Fintype X]
    (price : X → ℝ) (a : I → X → ℝ) {k gap : ℝ}
    (hprice : ∀ x,0≤price x)
    (hcol : ∀ x,(∑ i,a i x)≤k)
    (hrow : ∀ i,gap≤∑ x,price x*a i x) :
    (Fintype.card I:ℝ)*gap≤k*(∑ x,price x) := by
  classical
  calc
    _ = ∑ _i : I,gap := by simp
    _ ≤ ∑ i : I,∑ x,price x*a i x := Finset.sum_le_sum (fun i _ => hrow i)
    _ = ∑ x,price x*(∑ i,a i x) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ x,price x*k := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hcol x) (hprice x))
    _ = _ := by rw [← Finset.sum_mul,mul_comm]

#print axioms approximate_price_transfer
#print axioms sparse_price_mean_eq
#print axioms common_price_cap_transfer
#print axioms common_price_mass_lower
end SampleCompression.SeedResearch
