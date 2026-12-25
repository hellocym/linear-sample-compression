import SampleCompressionCommonPrice

/-! A branched reservoir: every gate touches at most k branches, and
each feature activates only one branch. This obstructs a bounded total
common dual price and a bounded point-mass localization at enlarged slack.
The quantitative entropy-cap argument is recorded in the research note. -/
namespace SampleCompression.SeedResearch

abbrev MultiGateDomain (m k d n : ℕ) := IncDomain m k ⊕ (Fin m × (Fin d × Fin n))
abbrev MultiGateIndex (m d n : ℕ) := Option (Fin m × (Fin d → Fin n))

def multiGateRow {m k d n : ℕ} (i : MultiGateIndex m d n) (x : MultiGateDomain m k d n) : Bool :=
  match i,x with
  | none,_ => false
  | some (b,_),Sum.inl G => decide (b∈G.val)
  | some (b,f),Sum.inr (c,j,t) => decide (b=c) && decide (f j=t)

def MultiGateClass (m k d n : ℕ) : Set (MultiGateDomain m k d n → Bool) :=
  Set.range (@multiGateRow m k d n)

/-- The VC bound is independent of the number of branches. A gate/feature
mixed set cannot be shattered, and gate-only traces obey the incidence bound. -/
theorem multigate_class_vc {m k d n : ℕ} (hk : k<2^d) :
    VCAtMost (MultiGateClass m k d n) d := by
  classical
  intro A hA
  by_cases hex : ∃ p : Fin m × (Fin d × Fin n),Sum.inr p∈A
  · obtain ⟨⟨i,j,t⟩,hx⟩ := hex
    obtain ⟨g,⟨o,rfl⟩,hfit⟩ := hA (fun _ => true)
    cases o with
    | none => have hh := hfit (Sum.inr (i,j,t)) hx; simp [multiGateRow] at hh
    | some o =>
      rcases o with ⟨b,f⟩
      have hb : b=i := by
        have hh := hfit (Sum.inr (i,j,t)) hx
        simp [multiGateRow] at hh
        exact hh.1
      have hgate (G : IncDomain m k) : Sum.inl G∉A := by
        intro hG
        let lab (x : MultiGateDomain m k d n) :=
          if x=Sum.inl G then !(decide (b∈G.val)) else true
        obtain ⟨g,⟨u,rfl⟩,hf⟩ := hA lab
        cases u with
        | none => have hh := hf (Sum.inr (i,j,t)) hx; simp [multiGateRow,lab] at hh
        | some u =>
          rcases u with ⟨c,v⟩
          have hc : c=i := by
            have hh := hf (Sum.inr (i,j,t)) hx
            simp [multiGateRow,lab] at hh
            exact hh.1
          have hh := hf (Sum.inl G) hG
          rw [hc,← hb] at hh
          by_cases hm : b∈G.val <;> simp [multiGateRow,lab,hm] at hh
      let B := Finset.univ.image (fun l : Fin d => (Sum.inr (b,l,f l) : MultiGateDomain m k d n))
      have hsub : A⊆B := by
        intro x hmem
        cases x with
        | inl G => exact (hgate G hmem).elim
        | inr p =>
          rcases p with ⟨c,l,v⟩
          have hh := hfit (Sum.inr (c,l,v)) hmem
          simp [multiGateRow] at hh
          exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,by rw [hh.1,hh.2]⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · have hgate (x : MultiGateDomain m k d n) (hx : x∈A) :
        ∃ G : IncDomain m k,x=Sum.inl G := by
      cases x with
      | inl G => exact ⟨G,rfl⟩
      | inr p => exact (hex ⟨p,hx⟩).elim
    by_contra hn
    have hlt : d<A.card := Nat.lt_of_not_ge hn
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    obtain ⟨G,rfl⟩ := hgate a ha
    let T := A.erase (Sum.inl G)
    let lab (v : ↑T → Bool) (x : MultiGateDomain m k d n) : Bool :=
      if hx : x∈T then v ⟨x,hx⟩ else true
    have pick (v : ↑T → Bool) :
        ∃ i : Fin m,i∈G.val ∧ ∀ x∈A,∀ B : IncDomain m k,x=Sum.inl B →
          incRow i B=lab v x := by
      obtain ⟨g,⟨o,rfl⟩,hf⟩ := hA (lab v)
      cases o with
      | none => have hh := hf (Sum.inl G) ha; simp [multiGateRow,lab,T] at hh
      | some p =>
        rcases p with ⟨i,f⟩
        have hi : i∈G.val := by simpa [multiGateRow,lab,T] using hf (Sum.inl G) ha
        refine ⟨i,hi,?_⟩
        intro x hx B he
        subst x
        exact hf (Sum.inl B) hx
    choose i hi hf using pick
    let f (v : ↑T → Bool) : ↑G.val := ⟨i v,hi v⟩
    have hInj : Function.Injective f := by
      intro v w he
      have hEq : i v=i w := congrArg Subtype.val he
      funext x
      have hxA := Finset.mem_of_mem_erase x.property
      obtain ⟨B,hB⟩ := hgate x.val hxA
      have hv := hf v x.val hxA B hB
      have hw := hf w x.val hxA B hB
      have hh : lab v x.val=lab w x.val := hv.symm.trans (hEq ▸ hw)
      simpa [lab,x.property] using hh
    have hcard := Fintype.card_le_of_injective f hInj
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at hcard
    have hT : d≤T.card := by dsimp [T]; rw [Finset.card_erase_of_mem ha]; omega
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) hT
    exact (Nat.not_le_of_lt hk) (hpow.trans (hcard.trans G.property))

def columnBranches {m k d n : ℕ} (x : MultiGateDomain m k d n) : Finset (Fin m) :=
  match x with
  | Sum.inl G => G.val
  | Sum.inr (b,_,_) => {b}

theorem columnBranches_card {m k d n : ℕ} (hk : 0<k) (x : MultiGateDomain m k d n) :
    (columnBranches x).card≤k := by
  cases x with
  | inl G => exact G.property
  | inr p => simpa [columnBranches] using (show 1≤k by omega)

theorem branch_off_support {m k d n : ℕ} (b : Fin m) (f : Fin d→Fin n)
    (x : MultiGateDomain m k d n) (h : b∉columnBranches x) :
    multiGateRow (some (b,f)) x=false := by
  cases x with
  | inl G => simpa [columnBranches,multiGateRow] using h
  | inr p => rcases p with ⟨c,j,t⟩; simp [columnBranches] at h; simp [multiGateRow,h]

/-- An arbitrary small key cannot touch every branch. The untouched branch
preserves the all-zero key trace while retaining its entire product. -/
theorem multigate_uncovered_branch {m k d n : ℕ} (hk : 0<k)
    (P : Finset (MultiGateDomain m k d n)) (hP : P.card*k<m) :
    ∃ b : Fin m,∀ x∈P,b∉columnBranches x := by
  classical
  let W := P.biUnion columnBranches
  have hW : W.card≤P.card*k := by
    calc
      _ ≤ ∑ x∈P,(columnBranches x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x∈P,k := Finset.sum_le_sum (fun x _ => columnBranches_card hk x)
      _ = _ := by simp
  have hex : ∃ b : Fin m,b∉W := by
    by_contra! hn
    have h : (Finset.univ : Finset (Fin m))⊆W := fun x _ => hn x
    have hh := Finset.card_le_card h
    rw [Finset.card_univ,Fintype.card_fin] at hh
    omega
  obtain ⟨b,hb⟩ := hex
  exact ⟨b,fun x hx hxb => hb (Finset.mem_biUnion.mpr ⟨x,hx,hxb⟩)⟩

/-- This is exactly the column error of the uniform product law on
branch b, relative to the all-zero sample (for n>0). -/
noncomputable def branchCharge {m k d n : ℕ} (b : Fin m)
    (x : MultiGateDomain m k d n) : ℝ :=
  match x with
  | Sum.inl G => if b∈G.val then 1 else 0
  | Sum.inr (c,_,_) => if b=c then 1/(n:ℝ) else 0

theorem branchCharge_sum {m k d n : ℕ} (hk : 0<k) (hn : 0<n)
    (x : MultiGateDomain m k d n) : (∑ b : Fin m,branchCharge b x)≤(k:ℝ) := by
  classical
  cases x with
  | inl G =>
    simp only [branchCharge]
    rw [← Finset.sum_filter]
    simpa using (show (G.val.card:ℝ)≤k by exact_mod_cast G.property)
  | inr p =>
    rcases p with ⟨c,j,t⟩
    simp only [branchCharge,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hh : 1≤(n:ℝ) := by exact_mod_cast hn
    have hh' : 1≤(k:ℝ) := by exact_mod_cast hk
    exact (div_le_one (by positivity)).mpr hh |>.trans hh'

theorem multigate_common_price_lower {m k d n : ℕ} (hk : 0<k) (hn : 0<n)
    (price : MultiGateDomain m k d n → ℝ) {gap : ℝ}
    (hprice : ∀ x,0≤price x)
    (hrow : ∀ b : Fin m,gap≤∑ x,price x*branchCharge b x) :
    (m:ℝ)*gap≤(k:ℝ)*(∑ x,price x) := by
  simpa only [Fintype.card_fin] using
    common_price_mass_lower price branchCharge hprice (branchCharge_sum hk hn) hrow

/-- The many-gate obstruction class is itself linearly compressible.
A positive observed column identifies <=k candidate branches. Keep one
positive feature per block; the other feature labels are decoded zero. -/
theorem multigate_small_seed_pool {m k d n : ℕ} (hk : 0<k) (hk' : k≤2^d) :
    SmallSeedPool (MultiGateClass m k d n) (d+1) (d+(d+1)) := by
  classical
  let B (U : Sample (MultiGateDomain m k d n)) :=
    U.biUnion (fun z => columnBranches z.1)
  let dec (U : Sample (MultiGateDomain m k d n)) (b : Fin m)
      (x : MultiGateDomain m k d n) : Bool :=
    match x with
    | Sum.inl G => decide (b∈G.val)
    | Sum.inr p => decide ((Sum.inr p,true)∈U)
  let pool (U : Sample (MultiGateDomain m k d n)) :=
    insert (fun _ => false) ((B U).image (dec U))
  refine ⟨pool,?_,?_⟩
  · intro U hU
    have hB : (B U).card≤U.card*k := by
      calc
        _ ≤ ∑ z∈U,(columnBranches z.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _z∈U,k := Finset.sum_le_sum (fun z _ => columnBranches_card hk z.1)
        _ = _ := by simp
    have hp (l : ℕ) : l+1≤2^l := by
      induction l with
      | zero => decide
      | succ l ih => rw [pow_succ]; omega
    calc
      _ ≤ ((B U).image (dec U)).card+1 := Finset.card_insert_le _ _
      _ ≤ U.card*k+1 := Nat.add_le_add_right (Finset.card_image_le.trans hB) _
      _ ≤ (d+1)*2^d+1 := Nat.add_le_add_right (Nat.mul_le_mul hU hk') _
      _ ≤ (d+2)*2^d := by
        calc
          _ ≤ (d+1)*2^d+2^d := Nat.add_le_add_left (by have hh := hp d; omega) _
          _ = _ := by ring
      _ ≤ 2^(d+1)*2^d := Nat.mul_le_mul_right _ (hp (d+1))
      _ = 2^(d+(d+1)) := by rw [pow_add]; ring
  · intro S hs
    by_cases hzero : Fits (fun _ => false) S
    · exact ⟨∅,Finset.empty_subset _,by simp,fun _ => false,Finset.mem_insert_self _ _,hzero⟩
    · simp only [Fits,not_forall] at hzero
      obtain ⟨x,y,hxy,hne⟩ := hzero
      have hy : y=true := by cases y <;> simp_all
      subst y
      obtain ⟨g,⟨o,rfl⟩,hfit⟩ := hs
      cases o with
      | none => have hh := hfit x true hxy; simp [multiGateRow] at hh
      | some v =>
        rcases v with ⟨b,f⟩
        let K := S.filter (fun z => z.2=true ∧ ∃ p,z.1=Sum.inr p)
        let T := (Finset.univ : Finset (Fin d)).image
          (fun j => ((Sum.inr (b,j,f j) : MultiGateDomain m k d n),true))
        have hKT : K⊆T := by
          intro z hz
          obtain ⟨hzS,hzb,p,hzp⟩ := Finset.mem_filter.mp hz
          rcases p with ⟨c,j,t⟩
          have he : z=(Sum.inr (c,j,t),true) := Prod.ext hzp hzb
          rw [he] at hzS ⊢
          have hh := hfit (Sum.inr (c,j,t)) true hzS
          simp [multiGateRow] at hh
          exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [hh.1,hh.2]⟩
        have hKc : K.card≤d := (Finset.card_le_card hKT).trans (Finset.card_image_le.trans (by simp))
        let U := insert (x,true) K
        have hUS : U⊆S := Finset.insert_subset_iff.mpr ⟨hxy,Finset.filter_subset _ _⟩
        have hUc : U.card≤d+1 := (Finset.card_insert_le _ _).trans (by omega)
        have hb : b∈columnBranches x := by
          cases x with
          | inl G => simpa [multiGateRow,columnBranches] using hfit (Sum.inl G) true hxy
          | inr p =>
            rcases p with ⟨c,j,t⟩
            have hh := hfit (Sum.inr (c,j,t)) true hxy
            simp [multiGateRow] at hh
            simpa [columnBranches] using hh.1
        have hBU : b∈B U := Finset.mem_biUnion.mpr ⟨(x,true),Finset.mem_insert_self _ _,hb⟩
        refine ⟨U,hUS,hUc,dec U b,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,hBU,rfl⟩),?_⟩
        intro y t hyS
        cases y with
        | inl G => exact hfit (Sum.inl G) t hyS
        | inr p =>
          cases t with
          | false =>
            have hnot : (Sum.inr p,true)∉U := by
              intro he
              have h1 := hfit (Sum.inr p) false hyS
              have h2 := hfit (Sum.inr p) true (hUS he)
              exact Bool.false_ne_true (h1.symm.trans h2)
            simp [dec,hnot]
          | true =>
            have hmem : (Sum.inr p,true)∈K := Finset.mem_filter.mpr ⟨hyS,rfl,p,rfl⟩
            have hh : (Sum.inr p,true)∈U := Finset.mem_insert_of_mem hmem
            simp [dec,hh]

theorem multigate_linear_compressible {m k d n : ℕ} (hd : 0<d) (hk : 0<k) (hk' : k≤2^d) :
    Compressible (MultiGateClass m k d n) (30*d) := by
  have h := SampleCompression.SideInformation.eliminate_all
    SampleCompression.FiniteTransport.bit_elimination
    (side_of_small_pool (multigate_small_seed_pool (m:=m) (n:=n) hk hk'))
  exact SampleCompression.SideInformation.compressible_mono h (by omega)

#print axioms multigate_small_seed_pool
#print axioms multigate_linear_compressible

#print axioms multigate_class_vc
#print axioms multigate_uncovered_branch
#print axioms multigate_common_price_lower
end SampleCompression.SeedResearch
