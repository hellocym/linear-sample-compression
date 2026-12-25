import SampleCompressionCommonSubseed
import SampleCompressionVCOneWeakTrace

/-! Positive counterpart to the arbitrary improper learner obstruction.
A proper consistent learner in VC dimension one does admit a common
subseed of size at most three: collect four outputs with disjoint errors. -/
namespace SampleCompression.SeedResearch
open SampleCompression.VCOne
universe u
variable {X : Type u}

def DisjointErrors (S : Sample X) (g f : X → Bool) : Prop :=
  ∀ p ∈ S, g p.1 ≠ p.2 → f p.1 = p.2

lemma disjointErrors_symm {S : Sample X} {g f : X → Bool}
    (h : DisjointErrors S g f) : DisjointErrors S f g := by
  intro p hp hf
  by_contra hg
  exact hf (h p hp hg)

def ErrorBlockers (H : Set (X → Bool)) (S : Sample X) : Prop :=
  ∀ g ∈ H, ¬ Fits g S → ∃ p ∈ S, g p.1 ≠ p.2 ∧
    ∀ f ∈ H, f p.1=p.2 → DisjointErrors S g f

theorem vcOne_errorBlockers [Fintype X] {H : Set (X → Bool)} {S : Sample X}
    (hd : VCAtMost H 1) (hs : Realizable H S) : ErrorBlockers H S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hs
  intro g hg hnot
  let D (p : X × Bool) : Finset (X → Bool) :=
    Finset.univ.filter (fun f => f ∈ H ∧ f p.1 ≠ p.2)
  let E := S.filter (fun p => g p.1 ≠ p.2)
  have hE : E.Nonempty := by
    simp only [Fits,not_forall] at hnot
    obtain ⟨x,b,hp,he⟩ := hnot
    exact ⟨(x,b),Finset.mem_filter.mpr ⟨hp,he⟩⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image E (fun q => (D q).card) hE
  obtain ⟨hpS,hpg⟩ := Finset.mem_filter.mp hp
  refine ⟨p,hpS,hpg,?_⟩
  intro f hf hfp q hqS hqg
  have hpb := htfit p.1 p.2 hpS
  have hqb := htfit q.1 q.2 hqS
  have hgp' : g p.1 ≠ target p.1 := hpb.symm ▸ hpg
  have hgq' : g q.1 ≠ target q.1 := hqb.symm ▸ hqg
  have hsub : D q ⊆ D p := by
    rcases comparable hd ht hg hgp' hgq' with hc | hc
    · have hrev : D p ⊆ D q := by
        intro z hz
        obtain ⟨_,hzH,hzp⟩ := Finset.mem_filter.mp hz
        have hh := hc ⟨hzH,hpb.symm ▸ hzp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzH,hqb ▸ hh.2⟩
      exact (Finset.eq_of_subset_of_card_le hrev
        (hmax q (Finset.mem_filter.mpr ⟨hqS,hqg⟩))).ge
    · intro z hz
      obtain ⟨_,hzH,hzq⟩ := Finset.mem_filter.mp hz
      have hh := hc ⟨hzH,hqb.symm ▸ hzq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzH,hpb ▸ hh.2⟩
  by_contra hbad
  exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hf,hbad⟩))).2.2 hfp

/-- Any proper sample-consistent learner can be used without relabeling the
training data if each erroneous output has a single error blocker. -/
theorem proper_subseed_of_blockers {H : Set (X → Bool)} {S : Sample X}
    (A : Sample X → X → Bool)
    (hA : ∀ K ⊆ S, A K ∈ H ∧ Fits (A K) K)
    (hb : ErrorBlockers H S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 3 ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  let L (T : Sample X) : Finset (X → Bool) := {A T}
  have memA (K : Sample X) : A K ∈ subseedPool L K :=
    Finset.mem_biUnion.mpr ⟨K,Finset.mem_powerset.mpr Finset.Subset.rfl,
      Finset.mem_singleton_self _⟩
  let Blocked (K : Sample X) (g : X → Bool) : Prop :=
    ∃ p ∈ K, g p.1 ≠ p.2 ∧ ∀ f ∈ H, f p.1=p.2 → DisjointErrors S g f
  have fresh {K : Sample X} {P : Finset (X → Bool)}
      (hKS : K ⊆ S) (hP : ∀ g ∈ P, Blocked K g) :
      A K ∉ P ∧ ∀ g ∈ P, DisjointErrors S g (A K) := by
    have h := hA K hKS
    constructor
    · intro hg
      obtain ⟨p,hp,hbad,_⟩ := hP _ hg
      exact hbad (h.2 p.1 p.2 hp)
    · intro g hg
      obtain ⟨p,hp,_,hblock⟩ := hP _ hg
      exact hblock _ h.1 (h.2 p.1 p.2 hp)
  have extend {P : Finset (X → Bool)} {K : Sample X}
      (hKS : K ⊆ S) (hP : ∀ g ∈ P, Blocked K g)
      (hd : ∀ g ∈ P, ∀ f ∈ P, g ≠ f → DisjointErrors S g f) :
      ∀ g ∈ insert (A K) P, ∀ f ∈ insert (A K) P, g ≠ f →
        DisjointErrors S g f := by
    intro g hg f hf hne
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact (hne rfl).elim
      · exact disjointErrors_symm ((fresh hKS hP).2 _ hf)
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact (fresh hKS hP).2 _ hg
      · exact hd _ hg _ hf hne
  have build : ∀ n : ℕ, ∃ K : Sample X, K ⊆ S ∧ K.card ≤ n ∧
      ((∃ g ∈ subseedPool L K, Fits g S) ∨
        ∃ P : Finset (X → Bool), P.card=n ∧ P ⊆ subseedPool L K ∧
          (∀ g ∈ P, Blocked K g) ∧
          ∀ g ∈ P, ∀ f ∈ P, g ≠ f → DisjointErrors S g f) := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅,Finset.empty_subset _,by simp,Or.inr ⟨∅,by simp,Finset.empty_subset _,?_,?_⟩⟩
      · simp
      · simp
    | succ n ih =>
      obtain ⟨K,hKS,hKc,hh⟩ := ih
      rcases hh with hex | ⟨P,hPc,hPsub,hP,hdisj⟩
      · exact ⟨K,hKS,hKc.trans (Nat.le_succ _),Or.inl hex⟩
      · by_cases hfit : Fits (A K) S
        · exact ⟨K,hKS,hKc.trans (Nat.le_succ _),Or.inl ⟨A K,memA K,hfit⟩⟩
        obtain ⟨p,hp,hpg,hblock⟩ := hb _ (hA K hKS).1 hfit
        let J := insert p K
        have hKJ : K ⊆ J := Finset.subset_insert _ _
        have hJS : J ⊆ S := Finset.insert_subset_iff.mpr ⟨hp,hKS⟩
        have hJc : J.card ≤ n+1 := (Finset.card_insert_le _ _).trans (by omega)
        refine ⟨J,hJS,hJc,Or.inr ⟨insert (A K) P,?_,?_,?_,extend hKS hP hdisj⟩⟩
        · rw [Finset.card_insert_of_notMem (fresh hKS hP).1,hPc]
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg
          · exact subseedPool_mono L hKJ (memA K)
          · exact subseedPool_mono L hKJ (hPsub hg)
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg
          · exact ⟨p,Finset.mem_insert_self _ _,hpg,hblock⟩
          · obtain ⟨q,hq,hbad,hbl⟩ := hP _ hg
            exact ⟨q,hKJ hq,hbad,hbl⟩
  obtain ⟨K,hKS,hKc,hh⟩ := build 3
  refine ⟨K,hKS,hKc,?_⟩
  rcases hh with ⟨g,hg,hfit⟩ | ⟨P,hPc,hPsub,hP,hdisj⟩
  · exact weakLaw_of_fitting_row hg hfit
  let Q := insert (A K) P
  have hQc : Q.card=4 := by
    dsimp [Q]
    rw [Finset.card_insert_of_notMem (fresh hKS hP).1,hPc]
  have hQsub : Q ⊆ subseedPool L K := Finset.insert_subset_iff.mpr ⟨memA K,hPsub⟩
  have hQdisj := extend hKS hP hdisj
  apply weakLaw_of_subpool hQsub (Finset.card_pos.mp (by omega))
  intro p hp
  have hbad : (Q.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro g hg f hf
    by_contra hne
    exact (Finset.mem_filter.mp hf).2 (hQdisj g (Finset.mem_filter.mp hg).1
      f (Finset.mem_filter.mp hf).1 hne p hp (Finset.mem_filter.mp hg).2)
  have hsum := Finset.card_filter_add_card_filter_not (s := Q) (p := fun g => g p.1=p.2)
  have hsum' : (Q.filter (fun g => g p.1=p.2)).card +
      (Q.filter (fun g => g p.1 ≠ p.2)).card = Q.card := by
    exact hsum
  rw [hQc] at hsum' ⊢
  omega

theorem vcOne_proper_consistent_subseed [Fintype X] {H : Set (X → Bool)}
    {S : Sample X} (hd : VCAtMost H 1) (hs : Realizable H S)
    (A : Sample X → X → Bool) (hA : ∀ K ⊆ S, A K ∈ H ∧ Fits (A K) K) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 3 ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S :=
  proper_subseed_of_blockers A hA (vcOne_errorBlockers hd hs)

#print axioms vcOne_errorBlockers
#print axioms proper_subseed_of_blockers
#print axioms vcOne_proper_consistent_subseed
end SampleCompression.SeedResearch
