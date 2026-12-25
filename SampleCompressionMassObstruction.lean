import SampleCompressionStrongLaw
import SampleCompressionSmallBudgetObstruction

/-! A second barrier: a constant-sized ensemble cannot be demanded of every
proper learner. Even one-point reachable strong laws may need exponentially
many distinct rows in a logarithmic VC parameter. The common union key may
still encode exponentially many rows, so this does not refute linear seeds. -/
namespace SampleCompression.SeedResearch
abbrev MassIndex (n : ℕ) := Fin n × Bool
abbrev MassPoint (n s : ℕ) := {W : Finset (MassIndex n) // W.card≤s}

def massFlip {n : ℕ} (i : MassIndex n) : MassIndex n := (i.1,!i.2)
theorem massFlip_involutive {n : ℕ} (i : MassIndex n) : massFlip (massFlip i)=i := by
  rcases i with ⟨i,b⟩
  cases b <;> rfl
theorem massFlip_ne {n : ℕ} (i : MassIndex n) : massFlip i≠i := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [massFlip]

def massRow {n s : ℕ} (i : MassIndex n) (x : MassPoint n s) : Bool :=
  decide (i∈x.val)

def massClass (n s : ℕ) : Set (MassPoint n s → Bool) :=
  Set.range (fun j : Option (MassIndex n) => match j with
    | none => fun _ => false
    | some i => massRow i)

def massNeg (n s : ℕ) : Sample (MassPoint n s) :=
  Finset.univ.image (fun x => (x,false))

def massSingleton {n s : ℕ} (hs : 0<s) (i : MassIndex n) : MassPoint n s :=
  ⟨{i},by simp; omega⟩

theorem massClass_vc {n s d : ℕ} (hd : 2*n+1≤2^d) : VCAtMost (massClass n s) d := by
  classical
  let C := Finset.univ.image (fun j : Option (MassIndex n) => match j with
    | none => fun _ : MassPoint n s => false
    | some i => massRow i)
  have he : (↑C : Set (MassPoint n s → Bool))=massClass n s := by ext g; simp [C,massClass]
  have hc : C.card≤2*n+1 := Finset.card_image_le.trans_eq (by simp [Nat.mul_comm])
  intro B hB
  have hp := SmallObstruction.shatter_card_lower (he.symm ▸ hB)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hp.trans (hc.trans hd))

lemma massUnused_exists {n s r : ℕ} (hr : r*s<2*n)
    (T : Sample (MassPoint n s)) (hT : T.card≤r) :
    ∃ i : MassIndex n, ∀ p∈T, i∉p.1.val := by
  classical
  let U := T.biUnion (fun p => p.1.val)
  have hc : U.card≤r*s := by
    calc
      _ ≤ ∑ p∈T,p.1.val.card := Finset.card_biUnion_le
      _ ≤ ∑ _p∈T,s := Finset.sum_le_sum (fun p _ => p.1.property)
      _ = T.card*s := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hT
  have hex : ∃ i : MassIndex n, i∉U := by
    by_contra hn
    push Not at hn
    have hh := Finset.card_le_card (show Finset.univ⊆U from fun i _ => hn i)
    simp at hh
    omega
  obtain ⟨i,hi⟩ := hex
  exact ⟨i,fun p hp hm => hi (Finset.mem_biUnion.mpr ⟨p,hp,hm⟩)⟩

noncomputable def massLearner {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n)
    (T : Sample (MassPoint n s)) : MassPoint n s → Bool := by
  classical
  exact if h : T⊆massNeg n s ∧ T.card≤r then
    if h1 : ∃ j : MassIndex n, T={(massSingleton hs j,false)} then
      massRow (massFlip (Classical.choose h1))
    else massRow (Classical.choose (massUnused_exists hr T h.2))
  else if hreal : Realizable (massClass n s) T then Classical.choose hreal
    else fun _ => false

theorem massLearner_small {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n)
    (T : Sample (MassPoint n s)) (hneg : T⊆massNeg n s) (hT : T.card≤r) :
    ∃ i : MassIndex n, massLearner hs hr T=massRow i ∧ Fits (massRow i) T := by
  classical
  unfold massLearner
  rw [dite_eq_left (And.intro hneg hT)]
  split
  · rename_i h1
    let j := Classical.choose h1
    have he : T={(massSingleton hs j,false)} := Classical.choose_spec h1
    refine ⟨massFlip j,rfl,?_⟩
    intro x b hp
    rw [he] at hp
    have hp' := Finset.mem_singleton.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
    simp [massRow,massSingleton,massFlip_ne j]
  · let i := Classical.choose (massUnused_exists hr T hT)
    have hu := Classical.choose_spec (massUnused_exists hr T hT)
    refine ⟨i,rfl,?_⟩
    intro x b hp
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp (hneg hp)
    have hb : b=false := (Prod.mk.inj he).2.symm
    have hnot : i∉x.val := hu (x,b) hp
    simp [massRow,hnot,hb]

theorem massLearner_proper {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n)
    (T : Sample (MassPoint n s)) (hreal : Realizable (massClass n s) T) :
    massLearner hs hr T ∈ massClass n s ∧ Fits (massLearner hs hr T) T := by
  by_cases h : T⊆massNeg n s ∧ T.card≤r
  · obtain ⟨i,he,hf⟩ := massLearner_small hs hr T h.1 h.2
    rw [he]
    exact ⟨⟨some i,rfl⟩,hf⟩
  · unfold massLearner
    rw [dite_eq_right h,dite_eq_left hreal]
    exact Classical.choose_spec hreal

theorem massLearner_reachable {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n) (hr0 : 0<r)
    (i : MassIndex n) :
    ∃ T : Sample (MassPoint n s), T⊆massNeg n s ∧ T.card=1 ∧
      massLearner hs hr T=massRow i := by
  classical
  let T : Sample (MassPoint n s) := {(massSingleton hs (massFlip i),false)}
  have hT : T⊆massNeg n s := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_image.mpr ⟨massSingleton hs (massFlip i),Finset.mem_univ _,rfl⟩
  have hc : T.card=1 := by simp [T]
  have h1 : ∃ j : MassIndex n, T={(massSingleton hs j,false)} := ⟨massFlip i,rfl⟩
  refine ⟨T,hT,hc,?_⟩
  unfold massLearner
  rw [dite_eq_left (show T⊆massNeg n s ∧ T.card≤r from ⟨hT,by omega⟩),dite_eq_left h1]
  have he := Classical.choose_spec h1
  have hj : Classical.choose h1 = massFlip i := by
    have hEq : massSingleton hs (massFlip i)=massSingleton hs (Classical.choose h1) := by
      have hh : (massSingleton hs (massFlip i),false) = (massSingleton hs (Classical.choose h1),false) :=
        Finset.singleton_inj.mp he
      exact (Prod.mk.inj hh).1
    exact (Finset.singleton_inj.mp (congrArg Subtype.val hEq)).symm
  rw [hj,massFlip_involutive]

theorem massRows_strong {n s : ℕ} (hs : 0<s) (hn : 0<n) (hlarge : 8*s≤2*n) :
    StrongLaw (Finset.univ.image (@massRow n s)) (massNeg n s) := by
  classical
  let C := Finset.univ.image (@massRow n s)
  have hinj : Function.Injective (@massRow n s) := by
    intro i j he
    by_contra hne
    have h := congrArg (fun f : MassPoint n s → Bool => f (massSingleton hs i)) he
    simp [massRow,massSingleton,Ne.symm hne] at h
  have hc : C.card=2*n := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]
  refine ⟨fun _ => 1,by simp [C,hc]; omega,?_⟩
  intro p hp
  have hb : p.2=false := by
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hp
    exact (Prod.mk.inj he).2.symm
  have hsub : C.filter (fun g => g p.1≠p.2) ⊆ p.1.val.image (@massRow n s) := by
    intro g hg
    obtain ⟨hgC,hbad⟩ := Finset.mem_filter.mp hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
    exact Finset.mem_image.mpr ⟨i,by simpa [massRow,hb] using hbad,rfl⟩
  have hbad : (C.filter (fun g => g p.1≠p.2)).card≤s :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans p.1.property)
  have hsum : (C.filter (fun g => g p.1=p.2)).card +
      (C.filter (fun g => g p.1≠p.2)).card=C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1=p.2)
  change 7*(∑ g∈C, (1:ℕ))≤8*(∑ g∈C.filter (fun g => g p.1=p.2),(1:ℕ))
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one]
  omega

theorem no_small_mass_ensemble {n s r : ℕ} (hs : 0<s) (hr : r*s<2*n)
    {F : Finset (MassPoint n s → Bool)} (hF : F.card≤s)
    (htrain : ∀ g∈F, ∃ T⊆massNeg n s, T.card≤r ∧ massLearner hs hr T=g) :
    ¬ WeakOn F (massNeg n s) := by
  classical
  have hrow (g : ↑F) : ∃ i : MassIndex n, g.val=massRow i := by
    obtain ⟨T,hT,hTc,hg⟩ := htrain g.val g.property
    obtain ⟨i,he,_⟩ := massLearner_small hs hr T hT hTc
    exact ⟨i,hg.symm.trans he⟩
  let idx (g : ↑F) := Classical.choose (hrow g)
  let W := F.attach.image idx
  have hW : W.card≤s := Finset.card_image_le.trans (by simpa using hF)
  let x : MassPoint n s := ⟨W,hW⟩
  have hp : (x,false)∈massNeg n s := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  apply no_weakOn_of_two_errors hp hp
  intro g hg
  left
  let a : ↑F := ⟨g,hg⟩
  have he : g=massRow (idx a) := Classical.choose_spec (hrow a)
  have hmem : idx a∈W := Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩
  rw [he]
  simp [massRow,x,hmem]

theorem mass_support_barrier {n s r d : ℕ}
    (hn : 0<n) (hs : 0<s) (hr0 : 0<r) (hr : r*s<2*n)
    (hlarge : 8*s≤2*n) (hd : 2*n+1≤2^d) :
    ∃ A : Sample (MassPoint n s) → MassPoint n s → Bool,
      VCAtMost (massClass n s) d ∧
      (∀ T, Realizable (massClass n s) T → A T∈massClass n s ∧ Fits (A T) T) ∧
      StrongLaw (Finset.univ.image (@massRow n s)) (massNeg n s) ∧
      (∀ g∈Finset.univ.image (@massRow n s), ∃ T⊆massNeg n s, T.card=1 ∧ A T=g) ∧
      ∀ F : Finset (MassPoint n s → Bool), F.card≤s →
        (∀ g∈F, ∃ T⊆massNeg n s, T.card≤r ∧ A T=g) →
        ¬ WeakOn F (massNeg n s) := by
  classical
  refine ⟨massLearner hs hr,massClass_vc hd,massLearner_proper hs hr,
    massRows_strong hs hn hlarge,?_,?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact massLearner_reachable hs hr hr0 i
  · intro F hF htrain
    exact no_small_mass_ensemble hs hr hF htrain

/-- With d=2k+2 and even short training sets of size 2^k, no ensemble with
at most 2^k distinct outputs can be weak. Every row of a strong law is already
reachable from a singleton, so this is not a failure of weak learnability. -/
theorem exponential_mass_support_barrier (k : ℕ) (hk : 2≤k) :
    let n := 2^(2*k)
    let s := 2^k
    let d := 2*k+2
    ∃ A : Sample (MassPoint n s) → MassPoint n s → Bool,
      VCAtMost (massClass n s) d ∧
      (∀ T, Realizable (massClass n s) T → A T∈massClass n s ∧ Fits (A T) T) ∧
      StrongLaw (Finset.univ.image (@massRow n s)) (massNeg n s) ∧
      (∀ g∈Finset.univ.image (@massRow n s), ∃ T⊆massNeg n s, T.card=1 ∧ A T=g) ∧
      ∀ F : Finset (MassPoint n s → Bool), F.card≤s →
        (∀ g∈F, ∃ T⊆massNeg n s, T.card≤s ∧ A T=g) →
        ¬ WeakOn F (massNeg n s) := by
  classical
  dsimp only
  have hn : 0<2^(2*k) := Nat.pow_pos (by decide)
  have hs : 0<2^k := Nat.pow_pos (by decide)
  have hss : (2^k)*(2^k)=2^(2*k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hs4 : (4:ℕ)≤2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  have hr : (2^k)*(2^k)<2*(2^(2*k)) := by rw [hss]; omega
  have hlarge : 8*(2^k)≤2*(2^(2*k)) := by
    have hh := Nat.mul_le_mul_right (2^k) hs4
    rw [hss] at hh
    omega
  have hd : 2*(2^(2*k))+1≤2^(2*k+2) := by rw [Nat.pow_add]; omega
  exact mass_support_barrier hn hs hs hr hlarge hd

#print axioms exponential_mass_support_barrier
#print axioms massClass_vc
#print axioms massLearner_proper
#print axioms massLearner_reachable
#print axioms massRows_strong
#print axioms no_small_mass_ensemble
end SampleCompression.SeedResearch
