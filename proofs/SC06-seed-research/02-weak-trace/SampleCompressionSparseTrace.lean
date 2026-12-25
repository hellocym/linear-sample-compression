import SampleCompressionCertifiedBlocks

/-! SC06-E: dual sparse trace construction. If each sample point is wrong
in at most q different remaining full-sample traces, a seed of at most
4q further examples suffices. This does not bound the length of any
individual error set or require exact disjoint-block certificates. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

lemma trace_agree_of_point_agree {K : Sample X} {f g : X → Bool}
    (h : ∀ p ∈ K, f p.1 = g p.1) : correctPoints f K = correctPoints g K := by
  classical
  ext p
  constructor <;> intro hp
  · obtain ⟨hpK,hpf⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpK,(h p hpK).symm.trans hpf⟩
  · obtain ⟨hpK,hpg⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpK,(h p hpK).trans hpg⟩

/-- A finite family of distinct sample traces can be distinguished by at most
as many sample points as there are traces. -/
theorem separating_seed (C : Finset (X → Bool)) (S : Sample X)
    (hsep : Set.InjOn (fun g => correctPoints g S) (↑C : Set (X → Bool))) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ C.card ∧
      Set.InjOn (fun g => correctPoints g K) (↑C : Set (X → Bool)) := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨∅,Finset.empty_subset _,by simp,by simp [Set.InjOn]⟩
  | @insert g C hg ih =>
    have hsepC : Set.InjOn (fun g => correctPoints g S) (↑C : Set (X → Bool)) :=
      hsep.mono (by intro f hf; exact Finset.mem_insert_of_mem hf)
    obtain ⟨K,hKS,hKc,hKin⟩ := ih hsepC
    by_cases hcoll : ∃ f ∈ C, correctPoints f K = correctPoints g K
    · obtain ⟨f,hf,he⟩ := hcoll
      have hfg : f ≠ g := fun hh => hg (hh ▸ hf)
      have hdiff : ∃ p ∈ S, f p.1 ≠ g p.1 := by
        by_contra hn
        push Not at hn
        exact hfg (hsep (Finset.mem_insert_of_mem hf) (Finset.mem_insert_self _ _) (trace_agree_of_point_agree hn))
      obtain ⟨p,hp,hne⟩ := hdiff
      let L := insert p K
      refine ⟨L,Finset.insert_subset_iff.mpr ⟨hp,hKS⟩,?_,?_⟩
      · rw [Finset.card_insert_of_notMem hg]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hKc 1)
      · have help {a : X → Bool} (ha : a ∈ C) (hh : correctPoints a L = correctPoints g L) : False := by
          have hhK := correctPoints_mono_eq (Finset.subset_insert _ _) hh
          have haf : a = f := hKin ha hf (hhK.trans he.symm)
          subst a
          exact hne (trace_eq_label hh (Finset.mem_insert_self _ _))
        intro a ha b hb hh
        have ha' : a=g ∨ a∈C := Finset.mem_insert.mp ha
        have hb' : b=g ∨ b∈C := Finset.mem_insert.mp hb
        rcases ha' with rfl | ha'
        · rcases hb' with rfl | hb'
          · rfl
          · exact (help hb' hh.symm).elim
        · rcases hb' with rfl | hb'
          · exact (help ha' hh).elim
          · exact hKin ha' hb' (correctPoints_mono_eq (Finset.subset_insert _ _) hh)
    · refine ⟨K,hKS,hKc.trans (by rw [Finset.card_insert_of_notMem hg]; omega),?_⟩
      intro a ha b hb hh
      have ha' : a=g ∨ a∈C := Finset.mem_insert.mp ha
      have hb' : b=g ∨ b∈C := Finset.mem_insert.mp hb
      rcases ha' with rfl | ha'
      · rcases hb' with rfl | hb'
        · rfl
        · exact (hcoll ⟨b,hb',hh.symm⟩).elim
      · rcases hb' with rfl | hb'
        · exact (hcoll ⟨a,ha',hh⟩).elim
        · exact hKin ha' hb' hh

noncomputable def badTraces (C : Finset (X → Bool)) (K0 : Sample X) (p : X × Bool) : Finset (X → Bool) :=
  by classical exact C.filter (fun g => Fits g K0 ∧ g p.1 ≠ p.2)

/-- A short initial seed followed by dual-sparse traces yields a weak law.
The sparsity counts distinct traces, not the raw number of hypotheses. -/
theorem weak_trace_of_sparse_error_traces {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} {S K0 : Sample X} {q : ℕ}
    (hpool : IsTraceSystem H pool) (hS : Realizable H S) (hK0 : K0 ⊆ S)
    (hq : 0 < q)
    (hbad : ∀ p ∈ S, (badTraces (pool S) K0 p).card ≤ q) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ K0.card+4*q ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  let C := (pool S).filter (fun g => Fits g K0)
  have hCH : (↑C : Set (X → Bool)) ⊆ H := by
    intro g hg
    exact (hpool S).1 (Finset.mem_filter.mp hg).1
  have hCsep : Set.InjOn (fun g => correctPoints g S) (↑C : Set (X → Bool)) :=
    (hpool S).2.2.mono (by intro g hg; exact (Finset.mem_filter.mp hg).1)
  have getRep (g : X → Bool) (hg : g ∈ H) (hfit : Fits g K0) :
      ∃ f ∈ C, correctPoints f S = correctPoints g S := by
    obtain ⟨f,hf,he⟩ := (hpool S).2.1 g hg
    exact ⟨f,Finset.mem_filter.mpr ⟨hf,trace_fit_transfer he hK0 hfit⟩,he⟩
  by_cases hsmall : C.card < 4*q
  · obtain ⟨L,hLS,hLc,hLsep⟩ := separating_seed C S hCsep
    let K := K0 ∪ L
    have hKS : K ⊆ S := Finset.union_subset hK0 hLS
    have hKc : K.card ≤ K0.card+4*q := (Finset.card_union_le _ _).trans (by omega)
    obtain ⟨f,hf,he⟩ := (hpool K).2.1 target ht
    have hfH := (hpool K).1 hf
    have hf0 : Fits f K0 := trace_fit_transfer he Finset.subset_union_left
      (fun x y hp => htfit x y (hK0 hp))
    obtain ⟨a,ha,hea⟩ := getRep f hfH hf0
    obtain ⟨b,hb,heb⟩ := getRep target ht (fun x y hp => htfit x y (hK0 hp))
    have hL : correctPoints a L = correctPoints b L :=
      (correctPoints_mono_eq hLS hea).trans
        ((correctPoints_mono_eq Finset.subset_union_right he).trans
        (correctPoints_mono_eq hLS heb).symm)
    have hab := hLsep ha hb hL
    have hfS : correctPoints f S = correctPoints target S := by rw [← hea,hab,heb]
    exact ⟨K,hKS,hKc,weakLaw_of_fitting_row hf (trace_fit_transfer hfS Finset.Subset.rfl htfit)⟩
  · obtain ⟨E,hEC,hEc⟩ := Finset.exists_subset_card_eq (show 4*q ≤ C.card by omega)
    have hEsep : Set.InjOn (fun g => correctPoints g S) (↑E : Set (X → Bool)) :=
      hCsep.mono (by exact hEC)
    obtain ⟨L,hLS,hLc,hLsep⟩ := separating_seed E S hEsep
    let K := K0 ∪ L
    have hKS : K ⊆ S := Finset.union_subset hK0 hLS
    have hKc : K.card ≤ K0.card+4*q := (Finset.card_union_le _ _).trans (by omega)
    have chooseRep (g : ↥E) : ∃ f ∈ pool K, Fits f K0 ∧ correctPoints f K = correctPoints g.val K := by
      have hg := hCH (hEC g.property)
      have hg0 : Fits g.val K0 := (Finset.mem_filter.mp (hEC g.property)).2
      obtain ⟨f,hf,he⟩ := (hpool K).2.1 g.val hg
      exact ⟨f,hf,trace_fit_transfer he Finset.subset_union_left hg0,he⟩
    choose f hf hff using chooseRep
    have hfinj : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      apply hLsep a.property b.property
      apply correctPoints_mono_eq Finset.subset_union_right
      calc
        correctPoints a.val K = correctPoints (f a) K := (hff a).2.symm
        _ = correctPoints (f b) K := by rw [he]
        _ = correctPoints b.val K := (hff b).2
    let P := E.attach.image f
    have hPc : P.card = 4*q := by
      rw [Finset.card_image_of_injective _ hfinj,Finset.card_attach,hEc]
    have hPP : P ⊆ pool K := by
      intro g hg
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hg
      exact hf a
    have hP0 : ∀ g ∈ P, Fits g K0 := by
      intro g hg
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hg
      exact (hff a).1
    have hPn : P.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨K,hKS,hKc,weakLaw_of_subpool hPP hPn ?_⟩
    intro p hp
    have hPbad : (P.filter fun g => g p.1 ≠ p.2).card ≤ q := by
      have hrep (g : ↥P) : ∃ a ∈ C, correctPoints a S = correctPoints g.val S :=
        getRep g.val ((hpool K).1 (hPP g.property)) (hP0 g.val g.property)
      let rep (g : ↥P) := Classical.choose (hrep g)
      have hrC (g : ↥P) : rep g ∈ C := (Classical.choose_spec (hrep g)).1
      have hrE (g : ↥P) : correctPoints (rep g) S = correctPoints g.val S :=
        (Classical.choose_spec (hrep g)).2
      have hri : Function.Injective rep := by
        intro g j he
        apply Subtype.ext
        apply (hpool K).2.2 (hPP g.property) (hPP j.property)
        apply correctPoints_mono_eq hKS
        exact (hrE g).symm.trans (he ▸ hrE j)
      let Q := P.attach.filter (fun g => g.val p.1 ≠ p.2)
      have hQc : Q.card = (P.filter fun g => g p.1 ≠ p.2).card := by
        have he : Q.image Subtype.val = P.filter (fun g => g p.1 ≠ p.2) := by
          ext g
          constructor
          · intro hg
            obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
            exact Finset.mem_filter.mpr ⟨a.property,(Finset.mem_filter.mp ha).2⟩
          · intro hg
            refine Finset.mem_image.mpr ⟨⟨g,(Finset.mem_filter.mp hg).1⟩,?_,rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,(Finset.mem_filter.mp hg).2⟩
        rw [← he,Finset.card_image_of_injective _ Subtype.val_injective]
      have hle : Q.card ≤ (badTraces (pool S) K0 p).card := by
        apply Finset.card_le_card_of_injOn rep
        · intro g hg
          obtain ⟨hgS,hg0⟩ := Finset.mem_filter.mp (hrC g)
          have hge := trace_eq_label (hrE g) hp
          exact Finset.mem_filter.mpr ⟨hgS,hg0,hge ▸ (Finset.mem_filter.mp hg).2⟩
        · exact hri.injOn
      exact hQc ▸ hle.trans (hbad p hp)
    have hsum : (P.filter (fun g => g p.1 = p.2)).card + (P.filter (fun g => g p.1 ≠ p.2)).card = P.card :=
      Finset.card_filter_add_card_filter_not (s := P) (fun g => g p.1 = p.2)
    omega

#print axioms separating_seed
#print axioms weak_trace_of_sparse_error_traces
end SampleCompression.SeedResearch

