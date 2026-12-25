import SampleCompressionLinearLower

/-! Relative-entropy candidate pools admit the same adaptive locality as
exact finite menus. A mixture may pay for the selected component's weight
rather than its candidate cardinality. This does not construct the general
linear-budget local cover. -/
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u v
variable {X : Type u}

theorem weighted_normal_prior_mixture {I : Type v} [Fintype I]
    (w : I→ℝ) (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (C : I→Finset (X→Bool)) (p : I→(X→Bool)→ℝ)
    (hnorm : ∀ i,NormalPrior (C i) (p i)) :
    ∃ (D : Finset (X→Bool)) (prior : (X→Bool)→ℝ),NormalPrior D prior ∧
      ∀ (i : I) (S : Sample X) (B L : ℕ),1≤(2:ℝ)^L*w i →
        PriorWeakLaw (C i) S (p i) B → PriorWeakLaw D S prior (B+L) := by
  classical
  let D := Finset.univ.biUnion C
  let mass (i : I) (g : X→Bool) := if g∈C i then p i g else 0
  let prior (g : X→Bool) := ∑ i,w i*mass i g
  have hsub (i : I) : C i⊆D := fun g hg => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩
  have hmass (i : I) (g : X→Bool) : 0≤mass i g := by
    by_cases hg : g∈C i
    · simpa [mass,hg] using (hnorm i).1 g hg
    · simp [mass,hg]
  have hprior (g : X→Bool) : 0≤prior g :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hmass i g))
  have hmass1 (i : I) : ∑ g∈D,mass i g=1 := by
    unfold mass
    rw [← Finset.sum_filter]
    have he : D.filter (fun g => g∈C i)=C i := by
      ext g
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hsub i h,h⟩⟩
    rw [he]
    exact (hnorm i).2
  have hprior1 : ∑ g∈D,prior g=1 := by
    unfold prior
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hmass1,mul_one]
    exact hw1
  refine ⟨D,prior,⟨fun g _ => hprior g,hprior1⟩,?_⟩
  intro i S B L hi hlaw
  refine priorWeakLaw_dominated_extension hlaw (hsub i) (fun g _ => hprior g) hprior1 ?_
  intro g hg
  have hpg := (hnorm i).1 g hg
  have hs : w i*mass i g≤prior g :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hmass j g)) (Finset.mem_univ i)
  calc
    p i g = 1*p i g := by ring
    _ ≤ ((2:ℝ)^L*w i)*p i g := mul_le_mul_of_nonneg_right hi hpg
    _ = (2:ℝ)^L*(w i*mass i g) := by simp [mass,hg,mul_assoc]
    _ ≤ (2:ℝ)^L*prior g := mul_le_mul_of_nonneg_left hs (by positivity)

theorem uniform_normal_prior_mixture {I : Type v} [Fintype I] [Nonempty I]
    (C : I→Finset (X→Bool)) (p : I→(X→Bool)→ℝ)
    (hnorm : ∀ i,NormalPrior (C i) (p i)) :
    ∃ (D : Finset (X→Bool)) (prior : (X→Bool)→ℝ),NormalPrior D prior ∧
      ∀ (i : I) (S : Sample X) (B L : ℕ),Fintype.card I≤2^L →
        PriorWeakLaw (C i) S (p i) B → PriorWeakLaw D S prior (B+L) := by
  let m : ℝ := Fintype.card I
  have hm : 0<m := by dsimp [m]; exact_mod_cast (show 0<Fintype.card I from Fintype.card_pos)
  let w : I→ℝ := fun _ => 1/m
  have hw : ∀ i,0≤w i := fun _ => div_nonneg (by norm_num) hm.le
  have hw1 : ∑ i,w i=1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change m*(1/m)=1
    field_simp
  obtain ⟨D,prior,hD,hmix⟩ := weighted_normal_prior_mixture w hw hw1 C p hnorm
  refine ⟨D,prior,hD,?_⟩
  intro i S B L hL hlaw
  apply hmix i S B L _ hlaw
  have hh : m≤(2:ℝ)^L := by dsimp [m]; exact_mod_cast hL
  change 1≤(2:ℝ)^L*(1/m)
  rw [mul_one_div]
  exact (le_div_iff₀ hm).mpr (by simpa using hh)

theorem singleton_prior_law {g : X→Bool} {S : Sample X} {B : ℕ} (hfit : Fits g S) :
    PriorWeakLaw {g} S (fun _ => 1) B := by
  classical
  refine ⟨fun _ _ => by norm_num,by simp,fun _ => 1,fun _ _ => by norm_num,by simp,?_,?_,?_⟩
  · intro f hf hh; norm_num
  · intro z hz
    have he : ({g} : Finset (X→Bool)).filter (fun f => f z.1=z.2)={g} := by
      apply Finset.filter_eq_self.mpr
      intro f hf
      rw [Finset.mem_singleton.mp hf]
      exact hfit z.1 z.2 hz
    rw [he]
    norm_num
  · simp
    positivity

/-- The relative-entropy version of the single-pivot gluing theorem.
The component identity is not transmitted; its KL cost is at most L. -/
theorem adaptive_fiber_prior_pool {H : Set (X→Bool)} {base : X→Bool}
    {r B L : ℕ} (hL : 2*(r+1)+1≤2^L)
    (hfib : ∀ x,PriorSeedPool (DisagreementFiber H base x) r B) :
    PriorSeedPool H (r+1) (B+L) := by
  classical
  choose P p hnorm hfit using fun x => normal_prior_seed_pool (hfib x)
  let I (U : Sample X) := Option (↑U × Bool)
  let subkey (U : Sample X) (z : ↑U) (b : Bool) := if b then U else U.erase z.val
  let C (U : Sample X) (i : I U) : Finset (X→Bool) :=
    match i with
    | none => {base}
    | some (z,b) => P z.val.1 (subkey U z b)
  let q (U : Sample X) (i : I U) : (X→Bool)→ℝ :=
    match i with
    | none => fun _ => 1
    | some (z,b) => p z.val.1 (subkey U z b)
  have hN (U : Sample X) (i : I U) : NormalPrior (C U i) (q U i) := by
    cases i with
    | none => exact ⟨fun _ _ => by norm_num,by simp [C,q]⟩
    | some z => exact hnorm z.1.val.1 (subkey U z.1 z.2)
  have make (U : Sample X) :
      ∃ (D : Finset (X→Bool)) (prior : (X→Bool)→ℝ),NormalPrior D prior ∧
      ∀ (i : I U) (S : Sample X) (B L : ℕ),Fintype.card (I U)≤2^L →
        PriorWeakLaw (C U i) S (q U i) B → PriorWeakLaw D S prior (B+L) := by
    exact uniform_normal_prior_mixture (C U) (q U) (hN U)
  choose pool prior _ hmix using make
  have hcard (U : Sample X) (hU : U.card≤r+1) : Fintype.card (I U)≤2^L := by
    dsimp [I]
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    exact (show U.card*2+1≤2*(r+1)+1 by omega).trans hL
  refine ⟨pool,prior,?_⟩
  intro S hs
  by_cases hb : Fits base S
  · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    exact hmix ∅ none S B L (hcard ∅ (by simp)) (singleton_prior_law hb)
  · obtain ⟨g,hg,hgS⟩ := hs
    simp only [Fits,not_forall] at hb
    obtain ⟨x,y,hxy,hne⟩ := hb
    have hgf : g∈DisagreementFiber H base x := ⟨hg,fun he => hne (he.symm.trans (hgS x y hxy))⟩
    obtain ⟨K,hKS,hKr,hlaw⟩ := hfit x S ⟨g,hgf,hgS⟩
    let z : X×Bool := (x,y)
    let U := insert z K
    have hzU : z∈U := Finset.mem_insert_self _ _
    have hUS : U⊆S := Finset.insert_subset_iff.mpr ⟨hxy,hKS⟩
    have hUr : U.card≤r+1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hKr 1)
    let zz : ↑U := ⟨z,hzU⟩
    refine ⟨U,hUS,hUr,?_⟩
    apply hmix U (some (zz,decide (z∈K))) S B L (hcard U hUr)
    have he : subkey U zz (decide (z∈K))=K := by
      by_cases hz : z∈K
      · have hEq : U=K := Finset.insert_eq_of_mem hz
        simp [subkey,hz,hEq]
      · have hEq : U.erase z=K := by
          ext t
          simp only [U,Finset.mem_erase,Finset.mem_insert]
          constructor
          · rintro ⟨hne',he'|ht⟩
            · exact (hne' he').elim
            · exact ht
          · intro ht
            exact ⟨fun h => hz (h ▸ ht),Or.inr ht⟩
        simp [subkey,hz,zz,hEq]
    simpa only [C,q,zz,z,he] using hlaw

/-- General key-dependent local priors are composed by mixing over every
possible pair of subsets of the retained union. Only the KL radius of
the successful local component matters, not its pool cardinality. -/
theorem keyed_cover_prior_pool {H : Set (X→Bool)} {F : Sample X→Set (X→Bool)}
    {a r B : ℕ} (hcover : KeyedLocalCover H F a)
    (hfam : ∀ K,PriorSeedPool (F K) r B) :
    PriorSeedPool H (a+r) (B+2*(a+r)) := by
  classical
  choose P p hnorm hfit using fun K => normal_prior_seed_pool (hfam K)
  let I (U : Sample X) := ↑U.powerset × ↑U.powerset
  let C (U : Sample X) (i : I U) := P i.1.val i.2.val
  let q (U : Sample X) (i : I U) := p i.1.val i.2.val
  have make (U : Sample X) :
      ∃ (D : Finset (X→Bool)) (prior : (X→Bool)→ℝ),NormalPrior D prior ∧
      ∀ (i : I U) (S : Sample X) (B L : ℕ),Fintype.card (I U)≤2^L →
        PriorWeakLaw (C U i) S (q U i) B → PriorWeakLaw D S prior (B+L) := by
    let _ : Nonempty (I U) :=
      ⟨⟨⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩,
        ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩⟩⟩
    exact uniform_normal_prior_mixture (C U) (q U) (fun i => hnorm i.1.val i.2.val)
  choose pool prior _ hmix using make
  refine ⟨pool,prior,?_⟩
  intro S hs
  obtain ⟨K,hKS,hKa,hreal⟩ := hcover S hs
  obtain ⟨V,hVS,hVr,hlaw⟩ := hfit K S hreal
  let U := K∪V
  have hUS : U⊆S := Finset.union_subset hKS hVS
  have hUc : U.card≤a+r := (Finset.card_union_le _ _).trans (Nat.add_le_add hKa hVr)
  let i : I U := (⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩,
    ⟨V,Finset.mem_powerset.mpr Finset.subset_union_right⟩)
  have hi : Fintype.card (I U)≤2^(2*(a+r)) := by
    dsimp [I]
    rw [Fintype.card_prod,Fintype.card_coe,Finset.card_powerset,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨U,hUS,hUc,hmix U i S B (2*(a+r)) hi hlaw⟩

theorem compressible_of_keyed_prior_cover {H : Set (X→Bool)} {F : Sample X→Set (X→Bool)}
    {a r B : ℕ} (hcover : KeyedLocalCover H F a)
    (hfam : ∀ K,PriorSeedPool (F K) r B) :
    Compressible H (195*(a+r)+90*B+3) := by
  apply compressible_mono (compressible_of_prior_pool (keyed_cover_prior_pool hcover hfam))
  omega

#print axioms keyed_cover_prior_pool
#print axioms compressible_of_keyed_prior_cover

#print axioms weighted_normal_prior_mixture
#print axioms uniform_normal_prior_mixture
#print axioms adaptive_fiber_prior_pool
end SampleCompression.SeedResearch
