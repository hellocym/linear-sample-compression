import SampleCompressionCommonSubseed
import SampleCompressionPriorityGap

/-! A strict improvement from allowing two representatives per trace:
the six-row VC=2 obstruction to a single one-seed representative now
has exact coverage with a one-point seed. -/
namespace SampleCompression.SeedResearch.SmallObstruction

def oneListRows (K : Sample (Fin 4)) : Finset (Fin 6) :=
  if (0,false) ∈ K then {0,1,3}
  else if (0,true) ∈ K then {3,5}
  else if (1,false) ∈ K then {0,1}
  else if (1,true) ∈ K then {1,3,5}
  else if (2,false) ∈ K then {0,1}
  else if (2,true) ∈ K then {0,1}
  else if (3,false) ∈ K then {0,2}
  else if (3,true) ∈ K then {0,2}
  else {2,4}

def listBucket (K : Sample (Fin 4)) (i : Fin 6) : Finset (Fin 6) :=
  (oneListRows K).filter (fun j => agreesTable K j i = true)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem listBucket_valid : ∀ (K : Sample (Fin 4)) (i : Fin 6), K.card≤1 →
    (listBucket K i).Nonempty ∧ (listBucket K i).card≤2 := by decide

def listCoverCheck (S : Sample (Fin 4)) : Bool :=
  (!(List.finRange 6).any (fitsTable S)) ||
    hardKeys.any (fun k => decide (keySample k ⊆ S ∧ (keySample k).card≤1) &&
      (List.finRange 6).any (fun i => decide (i ∈ oneListRows (keySample k)) && fitsTable S i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem listCoverCheck_all : ∀ S : Sample (Fin 4), listCoverCheck S=true := by decide

noncomputable def hardListPool (K : Sample (Fin 4)) : Finset (Fin 4 → Bool) :=
  by classical exact if K.card≤1 then (oneListRows K).image hardRow else tracePool hardClass K

noncomputable def hardTraceLists (K T : Sample (Fin 4)) : Finset (Fin 4 → Bool) :=
  by classical exact (hardListPool K).filter (fun g => correctPoints g K=T)

theorem hardListPool_proper (K : Sample (Fin 4)) :
    (↑(hardListPool K) : Set (Fin 4 → Bool)) ⊆ hardClass := by
  classical
  intro g hg
  change g ∈ hardListPool K at hg
  unfold hardListPool at hg
  split at hg
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨i,rfl⟩
  · exact tracePool_subset hardClass K hg

theorem hardTraceLists_system : IsTraceList hardClass hardTraceLists 1 := by
  classical
  intro K
  have hproper := hardListPool_proper K
  constructor
  · intro T _
    constructor
    · by_cases hk : K.card≤1
      · by_cases hn : (hardTraceLists K T).Nonempty
        · obtain ⟨g,hg⟩ := hn
          obtain ⟨i,rfl⟩ := hproper (Finset.mem_filter.mp hg).1
          have hiT := (Finset.mem_filter.mp hg).2
          have hsub : hardTraceLists K T ⊆ (listBucket K i).image hardRow := by
            intro f hf
            obtain ⟨hfP,hfT⟩ := Finset.mem_filter.mp hf
            unfold hardListPool at hfP
            rw [ite_eq_left hk] at hfP
            obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hfP
            exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
              ⟨hj,(agreesTable_iff K j i).mpr (hfT.trans hiT.symm)⟩,rfl⟩
          exact (Finset.card_le_card hsub).trans
            (Finset.card_image_le.trans (listBucket_valid K i hk).2)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
          decide
      · have hn : (hardTraceLists K T).card≤1 := by
          apply Finset.card_le_one.mpr
          intro f hf g hg
          obtain ⟨hfP,hfT⟩ := Finset.mem_filter.mp hf
          obtain ⟨hgP,hgT⟩ := Finset.mem_filter.mp hg
          unfold hardListPool at hfP hgP
          rw [ite_eq_right hk] at hfP hgP
          exact ((tracePool_is_system hardClass) K).2.2 hfP hgP (hfT.trans hgT.symm)
        exact hn.trans (by decide)
    · intro g hg
      obtain ⟨hgP,hgT⟩ := Finset.mem_filter.mp hg
      exact ⟨hproper hgP,hgT⟩
  · rintro g ⟨i,rfl⟩
    by_cases hk : K.card≤1
    · obtain ⟨j,hj⟩ := (listBucket_valid K i hk).1
      obtain ⟨hjP,hjT⟩ := Finset.mem_filter.mp hj
      refine ⟨hardRow j,Finset.mem_filter.mpr ⟨?_,(agreesTable_iff K j i).mp hjT⟩⟩
      unfold hardListPool
      rw [ite_eq_left hk]
      exact Finset.mem_image.mpr ⟨j,hjP,rfl⟩
    · obtain ⟨f,hf,hfT⟩ := tracePool_has_representative K (show hardRow i ∈ hardClass from ⟨i,rfl⟩)
      refine ⟨f,Finset.mem_filter.mpr ⟨?_,hfT⟩⟩
      unfold hardListPool
      rwa [ite_eq_right hk]

theorem hardClass_list_exact_one : ∀ S, Realizable hardClass S →
    ∃ K : Sample (Fin 4), K ⊆ S ∧ K.card≤1 ∧
      ∃ g ∈ subseedPool (hardTraceLists K) K, Fits g S := by
  classical
  rintro S ⟨g,⟨i,rfl⟩,hfit⟩
  have hreal : (List.finRange 6).any (fitsTable S)=true :=
    List.any_eq_true.mpr ⟨i,by simp,(fitsTable_iff S i).mpr hfit⟩
  have hc := listCoverCheck_all S
  unfold listCoverCheck at hc
  rw [hreal] at hc
  simp only [Bool.not_true,Bool.false_or] at hc
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true] at hk
  obtain ⟨hkey,hrow⟩ := hk
  obtain ⟨hKS,hKc⟩ := of_decide_eq_true hkey
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hrow
  simp only [Bool.and_eq_true] at hj
  obtain ⟨hjP,hjS⟩ := hj
  refine ⟨keySample k,hKS,hKc,hardRow j,?_,(fitsTable_iff S j).mp hjS⟩
  apply mem_subseedPool_iff.mpr
  refine ⟨correctPoints (hardRow j) (keySample k),Finset.filter_subset _ _,?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_,rfl⟩
  unfold hardListPool
  rw [ite_eq_left hKc]
  exact Finset.mem_image.mpr ⟨j,of_decide_eq_true hjP,rfl⟩

theorem hardClass_list_strict_gap :
    ¬ SelectableWeakTrace hardClass 1 ∧
      IsTraceList hardClass hardTraceLists 1 ∧
      ∀ S, Realizable hardClass S → ∃ K : Sample (Fin 4), K⊆S ∧ K.card≤1 ∧
        WeakLaw (subseedPool (hardTraceLists K) K) S := by
  refine ⟨hardClass_no_one_seed,hardTraceLists_system,?_⟩
  intro S hs
  obtain ⟨K,hKS,hKc,g,hg,hfit⟩ := hardClass_list_exact_one S hs
  exact ⟨K,hKS,hKc,weakLaw_of_fitting_row hg hfit⟩

#print axioms hardClass_list_exact_one
#print axioms hardClass_list_strict_gap
end SampleCompression.SeedResearch.SmallObstruction
