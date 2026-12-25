import SampleCompressionMultiGateObstruction
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An elementary universal Omega(d) lower bound, even counting auxiliary
bits as part of the total budget. Thus little-o(d) cannot hold. The
count permits inconsistent subsets, so is weaker than the exact
message count but has a clean elementary coefficient. -/
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
open scoped BigOperators

theorem weighted_powerset_sum {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ K∈U.powerset,4^(U.card-K.card) = 5^U.card := by
  classical
  have h := Finset.prod_add (fun _ : α => (1:ℕ)) (fun _ : α => 4) U
  simp only [show (1:ℕ)+4=5 by decide,Finset.prod_const,one_pow,one_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hK)]

/-- The total number of labels of a complete Boolean cube is 2^d.
A weighted count of distinct compression messages gives
32^d <= 25^d * 4^(k+b). -/
theorem full_cube_weighted_count {d k b : ℕ} (hk : k≤2*d)
    (h : SideCompressible (Set.univ : Set (Fin d→Bool)) k b) :
    32^d≤25^d*4^(k+b) := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  let S (f : Fin d→Bool) : Sample (Fin d) := Finset.univ.image (fun x => (x,f x))
  have hmem (f : Fin d→Bool) (x : Fin d) : (x,f x)∈S f :=
    Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have hreal (f : Fin d→Bool) : Realizable (Set.univ : Set (Fin d→Bool)) (S f) := by
    refine ⟨f,Set.mem_univ _,?_⟩
    intro x y hy
    obtain ⟨z,_,he⟩ := Finset.mem_image.mp hy
    have hh := Prod.mk.inj he
    exact (congrArg f hh.1).symm.trans hh.2
  let F := (Finset.univ : Finset (Fin d→Bool))
  let M (f : Fin d→Bool) := enc (S f)
  have finj : Function.Injective M := by
    intro f g he
    funext x
    have h₁ := (hok (S f) (hreal f)).2.2 x (f x) (hmem f x)
    have h₂ := (hok (S g) (hreal g)).2.2 x (g x) (hmem g x)
    change dec (M f) x=f x at h₁
    change dec (M g) x=g x at h₂
    rw [he] at h₁
    exact h₁.symm.trans h₂
  let U := (Finset.univ : Finset (Fin d×Bool))
  have hU : U.card=2*d := by simp [U,Fintype.card_prod,Nat.mul_comm]
  let All := U.powerset.product (Finset.univ : Finset (Fin (2^b)))
  let W (P : Sample (Fin d) × Fin (2^b)) : ℕ := 4^(2*d-P.1.card)
  have hsub : F.image M⊆All := by
    intro P hp
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),Finset.mem_univ _⟩
  have hlo : 2^d*4^(2*d-k)≤∑ P∈F.image M,W P := by
    calc
      _ = ∑ _f∈F,4^(2*d-k) := by simp [F]
      _ ≤ ∑ f∈F,W (M f) := Finset.sum_le_sum (fun f _ => by
        have hc := (hok (S f) (hreal f)).2.1
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hc _))
      _ = _ := by rw [Finset.sum_image finj.injOn]
  have htotal : ∑ P∈All,W P=2^b*5^(2*d) := by
    unfold All W
    rw [Finset.product_eq_sprod,Finset.sum_product]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Finset.mul_sum,← hU,weighted_powerset_sum]
    simp
  have hcount := hlo.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun P _ _ => Nat.zero_le (W P))).trans_eq htotal)
  have hmul := Nat.mul_le_mul_right (4^k) hcount
  have hleft : (2^d*4^(2*d-k))*4^k=32^d := by
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hk,pow_mul,← mul_pow]
    norm_num
  have hright : (2^b*5^(2*d))*4^k≤25^d*4^(k+b) := by
    have hb : 2^b≤4^b := Nat.pow_le_pow_left (by decide) _
    calc
      _ ≤ (4^b*5^(2*d))*4^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
      _ = _ := by rw [pow_mul,pow_add]; norm_num; ring
  exact hleft ▸ hmul.trans hright

theorem weighted_count_linear_lower {d budget : ℕ}
    (h : 32^d≤25^d*4^budget) : d≤6*budget := by
  by_contra hn
  have hd : 0<d := by omega
  have hq : 6*budget≤d := by omega
  have hh : (32^6)^d≤(25^6*4)^d := by
    calc
      _ = (32^d)^6 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 6 d]
      _ ≤ (25^d*4^budget)^6 := Nat.pow_le_pow_left h _
      _ = (25^6)^d*4^(6*budget) := by
        have h25 : ((25:ℕ)^d)^6 = (25^6)^d := by rw [← pow_mul,← pow_mul,Nat.mul_comm d 6]
        have h4 : (4^budget:ℕ)^6=4^(6*budget) := by rw [← pow_mul,Nat.mul_comm budget 6]
        rw [mul_pow,h25,h4]
      _ ≤ (25^6)^d*4^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq)
      _ = _ := by rw [mul_pow]
  have hh' : (25^6*4:ℕ)^d<(32^6:ℕ)^d := Nat.pow_lt_pow_left (by decide) (by omega)
  exact (not_lt_of_ge hh) hh'

theorem full_cube_side_linear_lower {d k b : ℕ}
    (h : SideCompressible (Set.univ : Set (Fin d→Bool)) k b) :
    d≤6*(k+b) := by
  by_cases hk : k≤2*d
  · exact weighted_count_linear_lower (full_cube_weighted_count hk h)
  · omega

theorem full_cube_linear_lower {d k : ℕ}
    (h : Compressible (Set.univ : Set (Fin d→Bool)) k) : d≤6*k := by
  simpa using full_cube_side_linear_lower
    (SampleCompression.DimensionHalving.side_of_compressible h)

theorem full_cube_vc (d : ℕ) : VCAtMost (Set.univ : Set (Fin d→Bool)) d := by
  intro A _
  simpa using Finset.card_le_univ A

theorem full_cube_shatters (d : ℕ) :
    Shatters (Set.univ : Set (Fin d→Bool)) Finset.univ := by
  intro b
  exact ⟨b,Set.mem_univ _,fun _ _ => rfl⟩

/-- Any eventual budget at most d/12, in particular any little-o(d)
budget, fails to compress all full Boolean cubes. -/
theorem no_universal_sublinear_budget (f : ℕ→ℕ)
    (hsmall : ∃ N : ℕ,∀ d≥N,12*f d≤d) :
    ¬ ∀ d,Compressible (Set.univ : Set (Fin d→Bool)) (f d) := by
  intro h
  obtain ⟨N,hN⟩ := hsmall
  let d := N+1
  have hlow := full_cube_linear_lower (h d)
  have hhigh := hN d (by dsimp [d]; omega)
  have hd : 0<d := by dsimp [d]; omega
  omega

#print axioms no_universal_sublinear_budget

#print axioms full_cube_weighted_count
#print axioms full_cube_side_linear_lower
#print axioms full_cube_linear_lower
end SampleCompression.SeedResearch
