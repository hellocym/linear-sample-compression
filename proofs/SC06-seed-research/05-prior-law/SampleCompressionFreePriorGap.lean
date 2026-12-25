import SampleCompressionPriorMenu
import SampleCompressionListGap

/-! A fixed finite ensemble gives a zero-KL prior. In the six-row example,
a one-point free prior yields a true size-one improper compression scheme,
although all single trace representative systems fail at that budget. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

noncomputable def indexedPrior {n : ℕ} (g : Fin n → X → Bool) (f : X → Bool) : ℝ :=
  by classical exact ((Finset.univ.filter (fun i => g i=f)).card:ℝ)/(n:ℝ)

theorem indexedPrior_zero_law {C : Finset (X → Bool)} {S : Sample X}
    {n : ℕ} (hn : 0<n) (g : Fin n → X → Bool) (hmem : ∀ i, g i∈C)
    (hgood : ∀ p∈S, 3*n≤4*(Finset.univ.filter (fun i => g i p.1=p.2)).card) :
    PriorWeakLaw C S (indexedPrior g) 0 := by
  classical
  let w (f : X → Bool) := (Finset.univ.filter (fun i => g i=f)).card
  let p := indexedPrior g
  have htotal : (∑ f∈C,w f)=n := by
    have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) C g
    change (∑ f∈C,w f) = (Finset.univ.filter (fun i => g i∈C)).card at hh
    rw [hh]
    have he : Finset.univ.filter (fun i => g i∈C) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => hmem i)
    rw [he,Finset.card_univ,Fintype.card_fin]
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hp : ∀ f∈C,0≤p f := by
    intro f hf
    exact div_nonneg (by positivity : 0≤(w f:ℝ)) hn'.le
  have hp1 : ∑ f∈C,p f=1 := by
    change (∑ f∈C,(w f:ℝ)/(n:ℝ))=1
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,htotal]
    rw [← div_eq_mul_inv,div_self hn'.ne']
  apply priorWeakLaw_of_domination p p hp hp1 hp hp1
  · intro z hz
    have he : (∑ f∈C.filter (fun f => f z.1=z.2),w f) =
        (Finset.univ.filter (fun i => g i z.1=z.2)).card := by
      have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
        (C.filter (fun f => f z.1=z.2)) g
      change (∑ f∈C.filter (fun f => f z.1=z.2),w f) = _ at hh
      rw [hh]
      congr 1
      ext i
      simp [hmem i]
    change 3≤4*(∑ f∈C.filter (fun f => f z.1=z.2),(w f:ℝ)/(n:ℝ))
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,he]
    rw [← div_eq_mul_inv,← mul_div_assoc]
    apply (le_div_iff₀ hn').mpr
    exact_mod_cast hgood z hz
  · intro f _
    simp

/-- At radius zero there are no second-part labels, hence no need for
SC05's generic side-information removal overhead. -/
theorem compressible_of_prior_pool_zero {H : Set (X → Bool)} {r : ℕ}
    (h : PriorSeedPool H r 0) : Compressible H r := by
  classical
  obtain ⟨pool,p,hpool⟩ := h
  have pick : ∀ S, Realizable H S → ∃ K : Sample X, K⊆S ∧ K.card≤r ∧
      Fits (priorMajority (pool K) (p K) ∅) S := by
    intro S hs
    obtain ⟨K,hK,hKr,hlaw⟩ := hpool S hs
    obtain ⟨U,_,hUc,hfit⟩ := prior_pool_key hs hlaw
    have hEmpty : U=∅ := Finset.card_eq_zero.mp (by omega)
    subst U
    refine ⟨K,hK,hKr,?_⟩
    intro x b hx
    simpa [writeKey] using hfit x b hx
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else ∅,
    fun K => priorMajority (pool K) (p K) ∅,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

end SampleCompression.SeedResearch

namespace SampleCompression.SeedResearch.SmallObstruction

def freePriorIndices (K : Sample (Fin 4)) : Fin 4 → Fin 6 :=
  if (0,false)∈K then ![1,3,3,3]
  else if (0,true)∈K then ![2,2,2,5]
  else if (1,false)∈K then ![2,2,2,2]
  else if (1,true)∈K then ![0,2,3,5]
  else if (2,false)∈K then ![3,3,3,4]
  else if (2,true)∈K then ![0,5,5,5]
  else if (3,false)∈K then ![0,0,0,3]
  else if (3,true)∈K then ![4,4,4,4]
  else ![1,1,1,1]

def freePriorFit (K S : Sample (Fin 4)) : Bool :=
  (List.finRange 4).all (fun x =>
    ((!decide ((x,false)∈S)) ||
      decide (3≤(Finset.univ.filter (fun j : Fin 4 => hardRow (freePriorIndices K j) x=false)).card)) &&
    ((!decide ((x,true)∈S)) ||
      decide (3≤(Finset.univ.filter (fun j : Fin 4 => hardRow (freePriorIndices K j) x=true)).card)))

def freePriorCoverCheck (S : Sample (Fin 4)) : Bool :=
  (!(List.finRange 6).any (fitsTable S)) ||
    hardKeys.any (fun k => decide (keySample k⊆S ∧ (keySample k).card≤1) &&
      freePriorFit (keySample k) S)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem freePriorCoverCheck_all : ∀ S : Sample (Fin 4), freePriorCoverCheck S=true := by decide

theorem freePriorFit_sound {K S : Sample (Fin 4)} (h : freePriorFit K S=true) :
    ∀ z∈S, 3*4≤4*(Finset.univ.filter (fun j : Fin 4 =>
      hardRow (freePriorIndices K j) z.1=z.2)).card := by
  classical
  intro z hz
  rcases z with ⟨x,b⟩
  have hh := List.all_eq_true.mp h x (by simp)
  simp only [Bool.and_eq_true] at hh
  cases b
  · have h1 := hh.1
    simp [hz] at h1
    change 3*4≤4*(Finset.univ.filter (fun j : Fin 4 => hardRow (freePriorIndices K j) x=false)).card
    omega
  · have h1 := hh.2
    simp [hz] at h1
    change 3*4≤4*(Finset.univ.filter (fun j : Fin 4 => hardRow (freePriorIndices K j) x=true)).card
    omega

noncomputable def hardFreeRows : Finset (Fin 4 → Bool) :=
  by classical exact Finset.univ.image hardRow

theorem hardClass_prior_one_zero : PriorSeedPool hardClass 1 0 := by
  classical
  refine ⟨fun _ => hardFreeRows,fun K => indexedPrior (fun j => hardRow (freePriorIndices K j)),?_⟩
  rintro S ⟨g,⟨i,rfl⟩,hfit⟩
  have hreal : (List.finRange 6).any (fitsTable S)=true :=
    List.any_eq_true.mpr ⟨i,by simp,(fitsTable_iff S i).mpr hfit⟩
  have hc := freePriorCoverCheck_all S
  unfold freePriorCoverCheck at hc
  rw [hreal] at hc
  simp only [Bool.not_true,Bool.false_or] at hc
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true] at hk
  obtain ⟨hKS,hKc⟩ := of_decide_eq_true hk.1
  refine ⟨keySample k,hKS,hKc,indexedPrior_zero_law (by decide)
    (fun j => hardRow (freePriorIndices (keySample k) j)) ?_ (freePriorFit_sound hk.2)⟩
  intro j
  exact Finset.mem_image.mpr ⟨freePriorIndices (keySample k) j,Finset.mem_univ _,rfl⟩

theorem hardClass_compress_one : Compressible hardClass 1 :=
  compressible_of_prior_pool_zero hardClass_prior_one_zero

theorem hardClass_prior_strict_gap : ¬ SelectableWeakTrace hardClass 1 ∧
    PriorSeedPool hardClass 1 0 ∧ Compressible hardClass 1 :=
  ⟨hardClass_no_one_seed,hardClass_prior_one_zero,hardClass_compress_one⟩

#print axioms indexedPrior_zero_law
#print axioms compressible_of_prior_pool_zero
#print axioms hardClass_prior_strict_gap
end SampleCompression.SeedResearch.SmallObstruction
