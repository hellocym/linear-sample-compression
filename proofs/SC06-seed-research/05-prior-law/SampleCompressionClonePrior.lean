import SampleCompressionPriorMenu
import SampleCompressionSparseLearnerTight

/-! Explicit finite VC<=2 counterexample to uniform raw version-space priors.
Private clone coordinates multiply hypotheses without changing their sample
error group. Geometrically increasing group sizes give arbitrary KL gaps. -/
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving

abbrev CloneIndex (n : ℕ) (m : Fin n → ℕ) := Σ i : Fin n, Fin (m i)
abbrev ClonePoint (n : ℕ) (m : Fin n → ℕ) := Fin n ⊕ CloneIndex n m

def cloneRow {n : ℕ} {m : Fin n → ℕ} (a : CloneIndex n m) : ClonePoint n m → Bool
  | .inl i => decide (i=a.1)
  | .inr b => decide (b=a)

noncomputable def cloneRows (n : ℕ) (m : Fin n → ℕ) : Finset (ClonePoint n m → Bool) :=
  by classical exact insert (fun _ => false) (Finset.univ.image cloneRow)

theorem cloneRow_injective {n : ℕ} {m : Fin n → ℕ} : Function.Injective (@cloneRow n m) := by
  intro a b he
  have h := congrArg (fun f : ClonePoint n m → Bool => f (Sum.inr a)) he
  simpa [cloneRow] using h.symm

theorem cloneRows_smallSupport (n : ℕ) (m : Fin n → ℕ) :
    (↑(cloneRows n m) : Set (ClonePoint n m → Bool)) ⊆ SmallSupport (ClonePoint n m) 2 := by
  classical
  intro g hg B hB
  change g ∈ cloneRows n m at hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · have he : B=∅ := Finset.eq_empty_of_forall_notMem (fun x hx => Bool.false_ne_true (hB x hx))
    simp [he]
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hg
    have hs : B⊆({Sum.inl a.1,Sum.inr a} : Finset (ClonePoint n m)) := by
      intro x hx
      have h := hB x hx
      cases x with
      | inl i =>
        have hi : i=a.1 := by simpa [cloneRow] using h
        subst i
        simp
      | inr b =>
        have hb : b=a := by simpa [cloneRow] using h
        subst b
        simp
    exact (Finset.card_le_card hs).trans (by simp)

theorem cloneRows_vc (n : ℕ) (m : Fin n → ℕ) :
    VCAtMost (↑(cloneRows n m) : Set (ClonePoint n m → Bool)) 2 := by
  intro A hA
  exact smallSupport_vc 2 A (fun b => by
    obtain ⟨g,hg,hfit⟩ := hA b
    exact ⟨g,cloneRows_smallSupport n m hg,hfit⟩)

def cloneNegative (n : ℕ) (m : Fin n → ℕ) : Sample (ClonePoint n m) :=
  Finset.univ.image (fun i : Fin n => (Sum.inl i,false))

theorem cloneNegative_realizable (n : ℕ) (m : Fin n → ℕ) :
    Realizable (↑(cloneRows n m) : Set (ClonePoint n m → Bool)) (cloneNegative n m) := by
  classical
  refine ⟨fun _ => false,Finset.mem_insert_self _ _,?_⟩
  intro x b hp
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hp
  exact (Prod.mk.inj he).2

noncomputable def cloneVersion {n : ℕ} {m : Fin n → ℕ} (K : Sample (ClonePoint n m)) :
    Finset (ClonePoint n m → Bool) :=
  by classical exact (cloneRows n m).filter (fun g => Fits g K)

theorem cloneRow_fits_negative {n : ℕ} {m : Fin n → ℕ}
    {K : Sample (ClonePoint n m)} (hK : K⊆cloneNegative n m) (a : CloneIndex n m) :
    Fits (cloneRow a) K ↔ (Sum.inl a.1,false)∉K := by
  constructor
  · intro hfit hp
    have h := hfit (Sum.inl a.1) false hp
    simp [cloneRow] at h
  · intro hnot x b hp
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (hK hp)
    obtain ⟨hx,hb⟩ := Prod.mk.inj he
    subst x
    subst b
    have hi : i≠a.1 := by
      intro he
      subst i
      exact hnot hp
    simp [cloneRow,hi]

noncomputable def cloneGroup {n : ℕ} {m : Fin n → ℕ} (i : Fin n) : Finset (ClonePoint n m → Bool) :=
  by classical exact (Finset.univ : Finset (Fin (m i))).image (fun j => cloneRow ⟨i,j⟩)

theorem cloneGroup_card {n : ℕ} {m : Fin n → ℕ} (i : Fin n) :
    (cloneGroup (m:=m) i).card=m i := by
  classical
  unfold cloneGroup
  rw [Finset.card_image_of_injective _,Finset.card_univ,Fintype.card_fin]
  intro a b h
  apply Fin.ext
  exact congrArg (fun x : CloneIndex n m => x.2.val) (cloneRow_injective h)

theorem cloneGroup_in_version {n : ℕ} {m : Fin n → ℕ}
    {K : Sample (ClonePoint n m)} (hK : K⊆cloneNegative n m)
    {i : Fin n} (hi : (Sum.inl i,false)∉K) : cloneGroup (m:=m) i⊆cloneVersion K := by
  classical
  intro g hg
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_univ _,rfl⟩),
     (cloneRow_fits_negative hK ⟨i,j⟩).mpr hi⟩

def cloneMultiplicity (n D : ℕ) (i : Fin n) : ℕ := (D*(n+1)+1)^(i.val+1)

theorem uniform_clone_prior_fails (r B : ℕ) :
    let n := r+1
    let D := 3^(B+2)
    let m := cloneMultiplicity n D
    let S := cloneNegative n m
    VCAtMost (↑(cloneRows n m) : Set (ClonePoint n m → Bool)) 2 ∧
    Realizable (↑(cloneRows n m) : Set (ClonePoint n m → Bool)) S ∧
    ∀ K : Sample (ClonePoint n m), K⊆S → K.card≤r →
      ¬ PriorWeakLaw (cloneVersion K) S (fun _ => 1/((cloneVersion K).card:ℝ)) B := by
  classical
  dsimp only
  let n := r+1
  let D := 3^(B+2)
  let M := D*(n+1)+1
  let m := cloneMultiplicity n D
  let S := cloneNegative n m
  refine ⟨cloneRows_vc n m,cloneNegative_realizable n m,?_⟩
  intro K hK hKr hlaw
  let U := (Finset.univ : Finset (Fin n)).filter (fun i => (Sum.inl i,false)∉K)
  have hU : U.Nonempty := by
    by_contra hn
    have hzero := Finset.not_nonempty_iff_eq_empty.mp hn
    have hall (i : Fin n) : (Sum.inl i,false)∈K := by
      by_contra hh
      have hu : i∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
      rw [hzero] at hu
      exact Finset.notMem_empty _ hu
    have hsub : S⊆K := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact hall i
    have hSc : S.card=n := by
      unfold S cloneNegative
      rw [Finset.card_image_of_injective _ (fun x y he => Sum.inl.inj ((Prod.mk.inj he).1)),
        Finset.card_univ,Fintype.card_fin]
    have hcc := Finset.card_le_card hsub
    omega
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image U Fin.val hU
  have hiK := (Finset.mem_filter.mp hi).2
  let C := cloneVersion K
  let z : ClonePoint n m × Bool := (Sum.inl i,false)
  let G := C.filter (fun g => g z.1=z.2)
  have hz : z∈S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hC : m i≤C.card := by
    rw [← cloneGroup_card (m:=m) i]
    exact Finset.card_le_card (cloneGroup_in_version hK hiK)
  let L := (Finset.univ : Finset (Fin n)).filter (fun j => j.val < i.val)
  let R := L.biUnion (fun j => cloneGroup (m:=m) j)
  have hGR : G⊆insert (fun _ => false) R := by
    intro g hg
    obtain ⟨hgC,hgood⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgH,hfit⟩ := Finset.mem_filter.mp hgC
    rcases Finset.mem_insert.mp hgH with rfl | hgH
    · exact Finset.mem_insert_self _ _
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hgH
      have haK := (cloneRow_fits_negative hK a).mp hfit
      have haU : a.1∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,haK⟩
      have hle := hmax a.1 haU
      have hne : i≠a.1 := by
        have hgood' : cloneRow a (Sum.inl i)=false := hgood
        simpa [cloneRow] using hgood'
      have hlt : a.1.val < i.val := by
        have hn : a.1.val≠i.val := fun he => hne (Fin.ext he.symm)
        omega
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨a.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩,
        Finset.mem_image.mpr ⟨a.2,Finset.mem_univ _,by cases a; rfl⟩⟩)
  have hM : 1≤M := by dsimp [M]; omega
  have hR : R.card≤n*M^i.val := by
    calc
      _ ≤ ∑ j∈L,(cloneGroup (m:=m) j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j∈L,M^i.val := by
        apply Finset.sum_le_sum
        intro j hj
        rw [cloneGroup_card]
        change M^(j.val+1)≤M^i.val
        exact Nat.pow_le_pow_right hM (by have hh := (Finset.mem_filter.mp hj).2; omega)
      _ = L.card*M^i.val := by simp
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (M^i.val) (Finset.card_le_univ L)
  have hpow : 1≤M^i.val := Nat.one_le_pow _ _ hM
  have hGcard : G.card≤(n+1)*M^i.val := by
    have hc := (Finset.card_le_card hGR).trans (Finset.card_insert_le _ _)
    rw [Nat.add_mul,one_mul]
    omega
  have hDm : D*G.card≤m i := calc
    _ ≤ D*((n+1)*M^i.val) := Nat.mul_le_mul_left _ hGcard
    _ = (D*(n+1))*M^i.val := by ring
    _ ≤ M*M^i.val := Nat.mul_le_mul_right _ (by dsimp [M]; omega)
    _ = m i := by simp [m,cloneMultiplicity,M,pow_succ,Nat.mul_comm]
  have hmass := prior_good_mass_lower hlaw z hz
  have hCpos : 0<C.card := by
    have hmp : 0<m i := Nat.pow_pos (by omega)
    omega
  have hGc : (D:ℝ)*(G.card:ℝ)≤(C.card:ℝ) := by exact_mod_cast hDm.trans hC
  have hcpos : 0<(C.card:ℝ) := by exact_mod_cast hCpos
  change 1<(3:ℝ)^(B+2)*(∑ _g∈G,1/(C.card:ℝ)) at hmass
  simp only [Finset.sum_const,nsmul_eq_mul] at hmass
  have he : (3:ℝ)^(B+2)=D := by dsimp [D]; norm_cast
  rw [he] at hmass
  have hlt := mul_lt_mul_of_pos_right hmass hcpos
  field_simp at hlt
  nlinarith

#print axioms cloneRows_vc
#print axioms uniform_clone_prior_fails
end SampleCompression.SeedResearch
