import SampleCompressionMultisetGap

/-! Finite multiset tests imply weighted tails, without any VC assumption. -/
namespace SampleCompression.SeedResearch
open scoped BigOperators
universe u v w
variable {A : Type v} {G : Type w} [Fintype A] [Fintype G]

noncomputable def tiltMass {n : ℕ} (w : A → ℝ) (t : Fin n → A) : ℝ :=
  ∏ j, w (t j)

def multisetErrors {n : ℕ} (bad : A → Bool) (t : Fin n → A) : ℕ :=
  ∑ j, if bad (t j) then 1 else 0

noncomputable def weightedBoolError (w : A → ℝ) (bad : A → Bool) : ℝ :=
  ∑ a, if bad a then w a else 0

omit [Fintype A] in
lemma tiltMass_nonneg {n : ℕ} {w : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (t : Fin n → A) : 0 ≤ tiltMass w t := by
  unfold tiltMass
  exact Finset.prod_nonneg fun _ _ => hw _

lemma tiltMass_sum {n : ℕ} {w : A → ℝ} (hw : (∑ a,w a)=1) :
    (∑ t : Fin n → A, tiltMass w t)=1 := by
  unfold tiltMass
  rw [← Fintype.sum_pow,hw,one_pow]

lemma multiset_moment {n : ℕ} (w : A → ℝ) (bad : A → Bool) (hw : (∑ a,w a)=1) :
    (∑ t : Fin n → A, tiltMass w t * (1/2:ℝ)^(multisetErrors bad t)) =
      (1-weightedBoolError w bad/2)^n := by
  classical
  let f : A → ℝ := fun a => w a*(if bad a then (1/2:ℝ) else 1)
  have hsum : (∑ a,f a)=1-weightedBoolError w bad/2 := by
    unfold weightedBoolError
    rw [← hw,div_eq_mul_inv,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    cases h : bad a <;> simp [f,h]
    ring
  rw [← hsum,Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro t _
  unfold tiltMass multisetErrors
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases h : bad (t j) <;> simp [f,h]

/-- Exponential moment certificate at empirical 1/16 vs weighted 1/8,
using length 48(B+1). -/
theorem multiset_bad_row_bound (B : ℕ) {w : A → ℝ} (hw : ∀ a, 0≤w a)
    (hw1 : (∑ a,w a)=1) (bad : A → Bool) (he : 1/8 < weightedBoolError w bad) :
    (∑ t : Fin (48*(B+1)) → A, if multisetErrors bad t≤3*(B+1)
       then tiltMass w t else 0) ≤ (1/2:ℝ)^(B+1) := by
  classical
  let n := 48*(B+1)
  let k := 3*(B+1)
  have herr : weightedBoolError w bad≤1 := by
    rw [← hw1]
    apply Finset.sum_le_sum
    intro a _
    unfold weightedBoolError at *
    split <;> simp [hw a]
  have hc : 0≤1-weightedBoolError w bad/2 := by linarith
  have hbase : 1-weightedBoolError w bad/2≤(15/16:ℝ) := by linarith
  have hmoment :=
    multiset_moment (n:=n) w bad hw1
  have hpoint (t : Fin n → A) :
      (if multisetErrors bad t≤k then tiltMass w t else 0) ≤
        (2:ℝ)^k * (tiltMass w t * (1/2:ℝ)^multisetErrors bad t) := by
    by_cases ht : multisetErrors bad t≤k
    · have hpow : (1/2:ℝ)^k≤(1/2:ℝ)^multisetErrors bad t :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
      have hh := mul_le_mul_of_nonneg_left hpow (tiltMass_nonneg hw t)
      have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0≤(2:ℝ)^k)
      have hone : (2:ℝ)^k*(tiltMass w t*(1/2:ℝ)^k)=tiltMass w t := by
        calc
          _ = tiltMass w t*((2:ℝ)^k*(1/2:ℝ)^k) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
      simp only [ht,ite_true]
      calc
        tiltMass w t = (2:ℝ)^k*(tiltMass w t*(1/2:ℝ)^k) := hone.symm
        _ ≤ _ := hh'
    · simp only [ht,ite_false]
      exact mul_nonneg (by positivity) (mul_nonneg (tiltMass_nonneg hw t) (by positivity))
  calc
    _ ≤ ∑ t : Fin n → A, (2:ℝ)^k*(tiltMass w t*(1/2:ℝ)^multisetErrors bad t) :=
      Finset.sum_le_sum fun t _ => hpoint t
    _ = (2:ℝ)^k*(1-weightedBoolError w bad/2)^n := by rw [← Finset.mul_sum,hmoment]
    _ ≤ (2:ℝ)^k*(15/16:ℝ)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hbase n) (by positivity)
    _ = ((2:ℝ)^3*(15/16:ℝ)^48)^(B+1) := by
      unfold k n
      rw [pow_mul,pow_mul,← mul_pow]
    _ ≤ (1/2:ℝ)^(B+1) := pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- The length-48(B+1) universal finite tuple test implies real-weight
tail mass 2^(-(B+1)). Probability on the candidate rows is arbitrary. -/
theorem finite_multiset_tail_transfer (B : ℕ) (w : A → ℝ) (p : G → ℝ)
    (bad : G → A → Bool) (hw : ∀ a,0≤w a) (hw1 : (∑ a,w a)=1)
    (hp : ∀ g,0≤p g) (hp1 : (∑ g,p g)=1)
    (ht : ∀ t : Fin (48*(B+1)) → A,
      (1/2:ℝ)^B ≤ ∑ g,if multisetErrors (bad g) t≤3*(B+1) then p g else 0) :
    (1/2:ℝ)^(B+1) ≤ ∑ g,if weightedBoolError w (bad g)≤1/8 then p g else 0 := by
  classical
  let n := 48*(B+1)
  let k := 3*(B+1)
  let c : ℝ := (1/2:ℝ)^(B+1)
  let good : G → ℝ := fun g => if weightedBoolError w (bad g)≤1/8 then p g else 0
  have hrow (g : G) :
      (∑ t : Fin n → A, tiltMass w t*(if multisetErrors (bad g) t≤k then p g else 0))
        ≤ good g + c*p g := by
    have hex :
        (∑ t : Fin n → A, tiltMass w t*(if multisetErrors (bad g) t≤k then p g else 0)) =
        (∑ t : Fin n → A, if multisetErrors (bad g) t≤k then tiltMass w t else 0)*p g := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : multisetErrors (bad g) t≤k <;> simp [h]
    rw [hex]
    by_cases hg : weightedBoolError w (bad g)≤1/8
    · have ht1 :
        (∑ t : Fin n → A, if multisetErrors (bad g) t≤k then tiltMass w t else 0)≤1 := by
        rw [← tiltMass_sum (n:=n) hw1]
        exact Finset.sum_le_sum fun t _ => by
          by_cases h : multisetErrors (bad g) t≤k <;> simp [h,tiltMass_nonneg hw t]
      have hm := mul_le_mul_of_nonneg_right ht1 (hp g)
      simp only [one_mul] at hm
      simp only [good,hg,ite_true]
      exact hm.trans (le_add_of_nonneg_right (mul_nonneg (by dsimp [c]; positivity) (hp g)))
    · have hm := multiset_bad_row_bound B hw hw1 (bad g) (lt_of_not_ge hg)
      simp only [good,hg,ite_false,zero_add]
      exact mul_le_mul_of_nonneg_right hm (hp g)
  have hleft : (1/2:ℝ)^B ≤
      ∑ t : Fin n → A, tiltMass w t*(∑ g,if multisetErrors (bad g) t≤k then p g else 0) := by
    have h := Finset.sum_le_sum (fun t (_ : t∈(Finset.univ : Finset (Fin n → A))) =>
      mul_le_mul_of_nonneg_left (ht t) (tiltMass_nonneg hw t))
    rw [← Finset.sum_mul,tiltMass_sum hw1,one_mul] at h
    exact h
  have hright :
      (∑ t : Fin n → A, tiltMass w t*(∑ g,if multisetErrors (bad g) t≤k then p g else 0))
      ≤ (∑ g,good g)+c := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ (∑ g : G, (good g+c*p g)) := Finset.sum_le_sum fun g _ => hrow g
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hp1,mul_one]
  have he : (1/2:ℝ)^B=2*c := by
    dsimp [c]
    rw [pow_succ]
    ring
  have hh := hleft.trans hright
  rw [he] at hh
  change c≤∑ g,good g
  linarith

/-- The finite empirical condition uses the same seed-fixed prior for every
tuple, not a separate prior for each weight or sample. -/
def EmpiricalPriorTail {X : Type u} (C : Finset (X→Bool)) (S : Sample X)
    (p : (X→Bool)→ℝ) (B : ℕ) : Prop :=
  ∀ t : Fin (48*(B+1)) → ↥S,
    (1/2:ℝ)^B ≤ ∑ g : ↥C, if multisetErrors (fun z : ↥S =>
      decide (g.val z.val.1 ≠ z.val.2)) t≤3*(B+1) then p g.val else 0

theorem empirical_prior_tail_to_weighted {X : Type u}
    {C : Finset (X→Bool)} {S : Sample X} {p : (X→Bool)→ℝ} {B : ℕ}
    (hp : NormalPrior C p) (ht : EmpiricalPriorTail C S p B) :
    WeightedPriorTail C S p (B+1) := by
  classical
  intro w hw hw1
  have h := finite_multiset_tail_transfer B (fun z : ↥S => w z.val)
    (fun g : ↥C => p g.val) (fun g z => decide (g.val z.val.1 ≠ z.val.2))
    (fun z => hw z.val z.property) (by simpa only [Finset.sum_coe_sort] using hw1)
    (fun g => hp.1 g.val g.property) (by simpa only [Finset.sum_coe_sort] using hp.2) ht
  have hW (g : ↥C) : weightedBoolError (fun z : ↥S => w z.val)
      (fun z => decide (g.val z.val.1 ≠ z.val.2)) = weightedErr S w g.val := by
    unfold weightedBoolError weightedErr
    simp only [decide_eq_true_eq]
    exact Finset.sum_coe_sort S (fun z => if g.val z.1 ≠ z.2 then w z else 0)
  have h' : (1/2:ℝ)^(B+1)≤ ∑ g∈C, if weightedErr S w g≤1/8 then p g else 0 := by
    calc
      _ ≤ ∑ g : ↥C, if weightedBoolError (fun z : ↥S => w z.val)
          (fun z => decide (g.val z.val.1 ≠ z.val.2))≤1/8 then p g.val else 0 := h
      _ = ∑ g : ↥C, if weightedErr S w g.val≤1/8 then p g.val else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        rw [hW g]
      _ = _ := Finset.sum_coe_sort C (fun g => if weightedErr S w g≤1/8 then p g else 0)
  rw [Finset.sum_filter]
  have hm := mul_le_mul_of_nonneg_left h' (by positivity : 0≤(2:ℝ)^(B+1))
  have hone : (2:ℝ)^(B+1)*(1/2:ℝ)^(B+1)=1 := by rw [← mul_pow]; norm_num
  rw [hone] at hm
  exact hm

#print axioms empirical_prior_tail_to_weighted

#print axioms multiset_moment
#print axioms multiset_bad_row_bound
#print axioms finite_multiset_tail_transfer

end SampleCompression.SeedResearch
