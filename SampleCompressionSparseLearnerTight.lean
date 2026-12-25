import SampleCompressionSparseLearner

/-! Tightness of the 3d common-seed budget for arbitrary consistent learners
on d-sparse concepts. This is a lower bound on that learner interface,
not on sample compression itself. -/
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving

def sparsePrefix (d n : ℕ) : Finset (Fin (4*d)) :=
  Finset.univ.filter (fun x => x.val<n)

theorem sparsePrefix_card {d n : ℕ} (h : n≤4*d) : (sparsePrefix d n).card=n := by
  classical
  let e : Fin n ↪ Fin (4*d) := Fin.castLEEmb h
  have he : sparsePrefix d n = Finset.univ.map e := by
    ext x
    constructor
    · intro hx
      have hxn := (Finset.mem_filter.mp hx).2
      exact Finset.mem_map.mpr ⟨⟨x.val,hxn⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · intro hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y.isLt⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

def negativePrefix (d n : ℕ) : Sample (Fin (4*d)) :=
  (sparsePrefix d n).image (fun x => (x,false))

lemma negativePrefix_mem {d n : ℕ} {p : Fin (4*d) × Bool} :
    p ∈ negativePrefix d n ↔ p.1.val<n ∧ p.2=false := by
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(Finset.mem_filter.mp hx).2,rfl⟩
  · rintro ⟨hx,hb⟩
    exact Finset.mem_image.mpr ⟨p.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,Prod.ext rfl hb.symm⟩

theorem negativePrefix_card {d n : ℕ} (h : n≤4*d) :
    (negativePrefix d n).card=n := by
  unfold negativePrefix
  rw [Finset.card_image_of_injective _ (fun x y he => congrArg Prod.fst he),sparsePrefix_card h]

lemma prefix_choice_exists (d : ℕ) (T : Sample (Fin (4*d))) (hT : T.card≤3*d) :
    ∃ W : Finset (Fin (4*d)),
      W ⊆ sparsePrefix d (T.card+d) \ T.image Prod.fst ∧ W.card=d := by
  have hp := sparsePrefix_card (d:=d) (n:=T.card+d) (by omega)
  have hh := Finset.card_le_card_sdiff_add_card
    (s := sparsePrefix d (T.card+d)) (t := T.image Prod.fst)
  have hc : (T.image Prod.fst).card≤T.card := Finset.card_image_le
  rw [hp] at hh
  exact Finset.exists_subset_card_eq (by omega : d≤(sparsePrefix d (T.card+d) \ T.image Prod.fst).card)

noncomputable def prefixChoice (d : ℕ) (T : Sample (Fin (4*d))) (hT : T.card≤3*d) :
    Finset (Fin (4*d)) := Classical.choose (prefix_choice_exists d T hT)

theorem prefixChoice_spec (d : ℕ) (T : Sample (Fin (4*d))) (hT : T.card≤3*d) :
    prefixChoice d T hT ⊆ sparsePrefix d (T.card+d) \ T.image Prod.fst ∧
      (prefixChoice d T hT).card=d :=
  Classical.choose_spec (prefix_choice_exists d T hT)

/-- A deterministic proper learner, globally consistent on every realizable
sample. On small all-negative inputs it chooses d unobserved prefix points. -/
noncomputable def prefixLearner (d : ℕ) (T : Sample (Fin (4*d))) : Fin (4*d) → Bool := by
  classical
  exact if hneg : T⊆negativePrefix d (4*d) then
    if hT : T.card≤3*d then fun x => decide (x∈prefixChoice d T hT)
    else fun _ => false
  else if hr : Realizable (SmallSupport (Fin (4*d)) d) T then Classical.choose hr
    else fun _ => false

theorem prefixLearner_small (d : ℕ) {T : Sample (Fin (4*d))}
    (hneg : T⊆negativePrefix d (4*d)) (hT : T.card≤3*d) :
    prefixLearner d T = fun x => decide (x∈prefixChoice d T hT) := by
  unfold prefixLearner
  rw [dite_eq_left hneg,dite_eq_left hT]

theorem prefixLearner_proper (d : ℕ) (T : Sample (Fin (4*d)))
    (hr : Realizable (SmallSupport (Fin (4*d)) d) T) :
    prefixLearner d T ∈ SmallSupport (Fin (4*d)) d ∧ Fits (prefixLearner d T) T := by
  classical
  by_cases hneg : T⊆negativePrefix d (4*d)
  · by_cases hc : T.card≤3*d
    · rw [prefixLearner_small d hneg hc]
      obtain ⟨hsub,hcard⟩ := prefixChoice_spec d T hc
      constructor
      · intro B hB
        have h : B⊆prefixChoice d T hc := fun x hx => of_decide_eq_true (hB x hx)
        exact (Finset.card_le_card h).trans_eq hcard
      · intro x b hp
        have hb := (negativePrefix_mem.mp (hneg hp)).2
        have hnot : x∉prefixChoice d T hc := by
          intro hx
          exact (Finset.mem_sdiff.mp (hsub hx)).2 (Finset.mem_image.mpr ⟨(x,b),hp,rfl⟩)
        change b=false at hb
        simp [hnot,hb]
    · have he : prefixLearner d T = fun _ => false := by
        unfold prefixLearner
        rw [dite_eq_left hneg,dite_eq_right hc]
      rw [he]
      constructor
      · intro B hB
        have hz : B=∅ := Finset.eq_empty_of_forall_notMem (fun x hx => Bool.false_ne_true (hB x hx))
        simp [hz]
      · intro x b hp
        exact (negativePrefix_mem.mp (hneg hp)).2.symm
  · unfold prefixLearner
    rw [dite_eq_right hneg,dite_eq_left hr]
    exact Classical.choose_spec hr

theorem smallSupport_exact_vc_lower (d : ℕ) :
    Shatters (SmallSupport (Fin (4*d)) d) (sparsePrefix d d) := by
  classical
  intro b
  let f (x : Fin (4*d)) := if x∈sparsePrefix d d then b x else false
  refine ⟨f,?_,?_⟩
  · intro B hB
    have hh : B⊆sparsePrefix d d := by
      intro x hx
      by_contra hn
      have hf := hB x hx
      simp [f,hn] at hf
    exact (Finset.card_le_card hh).trans_eq (sparsePrefix_card (by omega))
  · intro x hx
    simp [f,hx]

theorem negativePrefix_realizable (d : ℕ) :
    Realizable (SmallSupport (Fin (4*d)) d) (negativePrefix d (4*d)) := by
  refine ⟨fun _ => false,?_,?_⟩
  · intro B hB
    have hz : B=∅ := Finset.eq_empty_of_forall_notMem (fun x hx => Bool.false_ne_true (hB x hx))
    simp [hz]
  · intro x b hp
    exact (negativePrefix_mem.mp hp).2.symm

theorem sparseLearner_no_short_common_seed (d : ℕ) {K : Sample (Fin (4*d))}
    (hK : K⊆negativePrefix d (4*d)) (hkc : K.card<3*d) :
    ¬ WeakOn (subseedPool (fun T => {prefixLearner d T}) K) (negativePrefix d (4*d)) := by
  classical
  intro hw
  let B := negativePrefix d (K.card+d)
  have hBS : B⊆negativePrefix d (4*d) := by
    intro p hp
    obtain ⟨hx,hb⟩ := negativePrefix_mem.mp hp
    exact negativePrefix_mem.mpr ⟨by omega,hb⟩
  obtain ⟨g,hg,hgood⟩ := hw B hBS
  obtain ⟨T,hTK,hgT⟩ := mem_subseedPool_iff.mp hg
  have hgA := Finset.mem_singleton.mp hgT
  subst g
  have hTc : T.card≤3*d := (Finset.card_le_card hTK).trans (by omega)
  have hTneg := hTK.trans hK
  let W := prefixChoice d T hTc
  have hW := prefixChoice_spec d T hTc
  have hA := prefixLearner_small d hTneg hTc
  have hWcard : W.card=d := hW.2
  have hBcard : B.card=K.card+d := negativePrefix_card (by omega)
  have hbadSub : W.image (fun x => (x,false)) ⊆
      B.filter (fun p => prefixLearner d T p.1≠p.2) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have hxW := (Finset.mem_sdiff.mp (hW.1 hx)).1
    have hxt : x.val<T.card+d := (Finset.mem_filter.mp hxW).2
    have htk := Finset.card_le_card hTK
    have hxx : x.val<K.card+d := by omega
    exact Finset.mem_filter.mpr ⟨negativePrefix_mem.mpr ⟨hxx,rfl⟩,by
      rw [hA]
      change (decide (x∈W) : Bool)≠false
      simp [hx]⟩
  have hbad := Finset.card_le_card hbadSub
  rw [Finset.card_image_of_injective _ (fun x y he => congrArg Prod.fst he),hWcard] at hbad
  have hsum : (correctPoints (prefixLearner d T) B).card +
      (B.filter (fun p => prefixLearner d T p.1≠p.2)).card=B.card :=
    Finset.card_filter_add_card_filter_not (s := B) (fun p => prefixLearner d T p.1=p.2)
  omega

/-- The exact optimum is 3d for this fixed globally proper learner and sample. -/
theorem sparseLearner_exact_seed (d : ℕ) :
    VCAtMost (SmallSupport (Fin (4*d)) d) d ∧
    Shatters (SmallSupport (Fin (4*d)) d) (sparsePrefix d d) ∧
    (sparsePrefix d d).card=d ∧
    (∀ T, Realizable (SmallSupport (Fin (4*d)) d) T →
      prefixLearner d T ∈ SmallSupport (Fin (4*d)) d ∧ Fits (prefixLearner d T) T) ∧
    (∃ K : Sample (Fin (4*d)), K⊆negativePrefix d (4*d) ∧ K.card=3*d ∧
      WeakLaw (subseedPool (fun T => {prefixLearner d T}) K) (negativePrefix d (4*d))) ∧
    ∀ K : Sample (Fin (4*d)), K⊆negativePrefix d (4*d) → K.card<3*d →
      ¬ WeakLaw (subseedPool (fun T => {prefixLearner d T}) K) (negativePrefix d (4*d)) := by
  refine ⟨smallSupport_vc d,smallSupport_exact_vc_lower d,sparsePrefix_card (by omega),
    prefixLearner_proper d,?_,?_⟩
  · have hs := negativePrefix_realizable d
    have hA : ∀ K⊆negativePrefix d (4*d),
        prefixLearner d K ∈ SmallSupport (Fin (4*d)) d ∧ Fits (prefixLearner d K) K := by
      intro K hK
      obtain ⟨g,hg,hfit⟩ := hs
      exact prefixLearner_proper d K ⟨g,hg,fun x y hp => hfit x y (hK hp)⟩
    obtain ⟨K,hKS,hKc,hlaw⟩ := proper_subseed_smallSupport
      (H := SmallSupport (Fin (4*d)) d) (d:=d) Set.Subset.rfl hs (prefixLearner d) hA
    have hnot : ¬ K.card<3*d := fun h => sparseLearner_no_short_common_seed d hKS h (weakOn_of_law hlaw)
    exact ⟨K,hKS,by omega,hlaw⟩
  · intro K hK hkc hlaw
    exact sparseLearner_no_short_common_seed d hK hkc (weakOn_of_law hlaw)

#print axioms prefixLearner_proper
#print axioms sparseLearner_no_short_common_seed
#print axioms sparseLearner_exact_seed
end SampleCompression.SeedResearch
