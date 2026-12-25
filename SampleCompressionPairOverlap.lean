import SampleCompressionSparseLearner

/-! Approximate blocking with two errors permitted at each coordinate.
If distinct proper outputs have bounded pairwise error intersections, then
we can retain those intersections instead of their (possibly huge) errors. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

def pairSeedCost (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pairSeedCost r n + 1 + n*r

theorem pairSeedCost_seven (r : ℕ) : pairSeedCost r 7 = 7+21*r := by
  simp [pairSeedCost]
  ring

noncomputable def pairOverlap (g f : X → Bool) (S : Sample X) : Sample X :=
  by classical exact deviations g S ∩ deviations f S

theorem proper_subseed_pair_overlap {H : Set (X → Bool)} {S K0 : Sample X}
    (A : Sample X → X → Bool) (hK0 : K0⊆S)
    (hA : ∀ K⊆S, A K∈H ∧ Fits (A K) K)
    {r : ℕ} (hover : ∀ g∈H, ∀ f∈H, g≠f → Fits g K0 → Fits f K0 →
      (pairOverlap g f S).card≤r) :
    ∃ K : Sample X, K⊆S ∧ K.card≤K0.card+7+21*r ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  let L (T : Sample X) : Finset (X → Bool) := {A T}
  let E (g : X → Bool) := deviations g S
  let Invar (K : Sample X) (P : Finset (X → Bool)) : Prop :=
    (∀ g∈P, g∈H ∧ Fits g K0 ∧ ¬ Fits g K) ∧
    (∀ g∈P, ∀ f∈P, g≠f → E g ∩ E f ⊆ K) ∧
    (∀ p∈S, (P.filter (fun g => g p.1≠p.2)).card≤2)
  have memA (K : Sample X) : A K ∈ subseedPool L K :=
    mem_subseedPool_iff.mpr ⟨K,Finset.Subset.rfl,Finset.mem_singleton_self _⟩
  have fresh {K : Sample X} {P : Finset (X → Bool)}
      (hKS : K⊆S) (hP : Invar K P) : A K∉P :=
    fun hg => (hP.1 _ hg).2.2 (hA K hKS).2
  have countExtend {K : Sample X} {P : Finset (X → Bool)}
      (hKS : K⊆S) (hP : Invar K P) :
      ∀ p∈S, ((insert (A K) P).filter (fun g => g p.1≠p.2)).card≤2 := by
    intro p hp
    by_cases hbad : A K p.1≠p.2
    · have hOne : (P.filter (fun g => g p.1≠p.2)).card≤1 := by
        apply Finset.card_le_one.mpr
        intro g hg f hf
        by_contra hne
        obtain ⟨hgP,hgp⟩ := Finset.mem_filter.mp hg
        obtain ⟨hfP,hfp⟩ := Finset.mem_filter.mp hf
        have hpm : p ∈ E g ∩ E f := Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hp,Ne.symm hgp⟩,
           Finset.mem_filter.mpr ⟨hp,Ne.symm hfp⟩⟩
        exact hbad ((hA K hKS).2 p.1 p.2 (hP.2.1 _ hgP _ hfP hne hpm))
      rw [Finset.filter_insert,ite_eq_left hbad]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [Finset.filter_insert,ite_eq_right hbad]
      exact hP.2.2 p hp
  have build : ∀ n : ℕ, ∃ K : Sample X, K0⊆K ∧ K⊆S ∧
      K.card≤K0.card+pairSeedCost r n ∧
      ((∃ g∈subseedPool L K, Fits g S) ∨
        ∃ P : Finset (X → Bool), P.card=n ∧ P⊆subseedPool L K ∧ Invar K P) := by
    intro n
    induction n with
    | zero =>
      refine ⟨K0,Finset.Subset.rfl,hK0,by simp [pairSeedCost],Or.inr
        ⟨∅,by simp,Finset.empty_subset _,?_⟩⟩
      simp [Invar]
    | succ n ih =>
      obtain ⟨K,h0K,hKS,hKc,hh⟩ := ih
      rcases hh with hex | ⟨P,hPc,hPsub,hP⟩
      · exact ⟨K,h0K,hKS,hKc.trans (by simp [pairSeedCost]; omega),Or.inl hex⟩
      · by_cases hfit : Fits (A K) S
        · exact ⟨K,h0K,hKS,hKc.trans (by simp [pairSeedCost]; omega),
            Or.inl ⟨A K,memA K,hfit⟩⟩
        have hf := hA K hKS
        have hfit0 : Fits (A K) K0 := fun x y hp => hf.2 x y (h0K hp)
        have hnew := fresh hKS hP
        simp only [Fits,not_forall] at hfit
        obtain ⟨x,b,hpS,hbad⟩ := hfit
        let B := P.biUnion (fun g => E g ∩ E (A K))
        let J := insert (x,b) (K ∪ B)
        have hBcard : B.card≤n*r := by
          calc
            _ ≤ ∑ g∈P, (E g ∩ E (A K)).card := Finset.card_biUnion_le
            _ ≤ ∑ _g∈P, r := by
              apply Finset.sum_le_sum
              intro g hg
              have hgH := hP.1 g hg
              exact hover g hgH.1 (A K) hf.1 (fun he => hnew (he ▸ hg)) hgH.2.1 hfit0
            _ = n*r := by simp [hPc]
        have hBS : B⊆S := by
          intro p hp
          obtain ⟨g,_,hpg⟩ := Finset.mem_biUnion.mp hp
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hpg).1).1
        have hKJ : K⊆J := fun p hp => Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
        have hBJ : B⊆J := fun p hp => Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)
        have hJS : J⊆S := Finset.insert_subset_iff.mpr ⟨hpS,Finset.union_subset hKS hBS⟩
        have hJc : J.card≤K0.card+pairSeedCost r (n+1) := by
          calc
            _ ≤ (K∪B).card+1 := Finset.card_insert_le _ _
            _ ≤ K.card+B.card+1 := by have hh := Finset.card_union_le K B; omega
            _ ≤ _ := by simp [pairSeedCost]; omega
        refine ⟨J,h0K.trans hKJ,hJS,hJc,Or.inr
          ⟨insert (A K) P,by rw [Finset.card_insert_of_notMem hnew,hPc],?_,?_⟩⟩
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg
          · exact subseedPool_mono L hKJ (memA K)
          · exact subseedPool_mono L hKJ (hPsub hg)
        · refine ⟨?_,?_,countExtend hKS hP⟩
          · intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg
            · exact ⟨hf.1,hfit0,fun h => hbad (h x b (Finset.mem_insert_self _ _))⟩
            · obtain ⟨hgH,hgf0,hgf⟩ := hP.1 _ hg
              exact ⟨hgH,hgf0,fun hh => hgf (fun x y hp => hh x y (hKJ hp))⟩
          · intro g hg f hfm hne p hpm
            rcases Finset.mem_insert.mp hg with rfl | hg
            · rcases Finset.mem_insert.mp hfm with rfl | hfm
              · exact (hne rfl).elim
              · exact hBJ (Finset.mem_biUnion.mpr ⟨f,hfm,by rw [Finset.inter_comm]; exact hpm⟩)
            · rcases Finset.mem_insert.mp hfm with rfl | hfm
              · exact hBJ (Finset.mem_biUnion.mpr ⟨g,hg,hpm⟩)
              · exact hKJ (hP.2.1 _ hg _ hfm hne hpm)
  obtain ⟨K,_,hKS,hKc,hh⟩ := build 7
  refine ⟨K,hKS,by rw [pairSeedCost_seven] at hKc; omega,?_⟩
  rcases hh with ⟨g,hg,hfit⟩ | ⟨P,hPc,hPsub,hP⟩
  · exact weakLaw_of_fitting_row hg hfit
  let Q := insert (A K) P
  have hQc : Q.card=8 := by
    dsimp [Q]
    rw [Finset.card_insert_of_notMem (fresh hKS hP),hPc]
  have hQsub : Q⊆subseedPool L K := Finset.insert_subset_iff.mpr ⟨memA K,hPsub⟩
  refine weakLaw_of_subpool hQsub (Finset.card_pos.mp (by omega)) ?_
  intro p hp
  have hbad := countExtend hKS hP p hp
  have hsum : (Q.filter (fun g => g p.1=p.2)).card +
      (Q.filter (fun g => g p.1≠p.2)).card=Q.card :=
    Finset.card_filter_add_card_filter_not (s := Q) (fun g => g p.1=p.2)
  change (Q.filter (fun g => g p.1≠p.2)).card≤2 at hbad
  omega

#print axioms proper_subseed_pair_overlap
end SampleCompression.SeedResearch
