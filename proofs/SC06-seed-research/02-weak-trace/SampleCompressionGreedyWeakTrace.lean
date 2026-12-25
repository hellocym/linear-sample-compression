import SampleCompressionSmallSupportWeakTrace

/-! SC06-E: greedy maximal error blocks. An arbitrary class (not necessarily
a downward-closed class) has a short weak trace seed if all hypotheses in a
short initial version space have bounded error on the sample. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem weak_trace_of_bounded_version_errors {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} {S K0 : Sample X} {r : ℕ}
    (hpool : IsTraceSystem H pool) (hS : Realizable H S) (hK0 : K0 ⊆ S)
    (hbound : ∀ g ∈ H, Fits g K0 → (deviations g S).card ≤ r) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ K0.card+4*r ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  have maxPick (U : Sample X) (hU : U ⊆ S) :
      ∃ g ∈ H, Fits g U ∧ ∀ f ∈ H, Fits f U → (deviations f S).card ≤ (deviations g S).card := by
    let F := S.powerset.filter (fun B => ∃ g ∈ H, Fits g U ∧ deviations g S = B)
    have hF : F.Nonempty := by
      refine ⟨deviations target S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩⟩
      exact ⟨target,ht,fun x y hp => htfit x y (hU hp),rfl⟩
    obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image F Finset.card hF
    obtain ⟨g,hg,hgU,hgB⟩ := (Finset.mem_filter.mp hB).2
    refine ⟨g,hg,hgU,?_⟩
    intro f hf hfU
    have hfF : deviations f S ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),f,hf,hfU,rfl⟩
    simpa only [hgB] using hmax (deviations f S) hfF
  let pick (U : Sample X) : X → Bool :=
    if hU : U ⊆ S then Classical.choose (maxPick U hU) else target
  have hpick (U : Sample X) (hU : U ⊆ S) :
      pick U ∈ H ∧ Fits (pick U) U ∧
      ∀ f ∈ H, Fits f U → (deviations f S).card ≤ (deviations (pick U) S).card := by
    simpa only [pick,dite_eq_left hU] using Classical.choose_spec (maxPick U hU)
  let seed : ℕ → Sample X := Nat.rec K0 (fun _ U => U ∪ deviations (pick U) S)
  have hsuc (n : ℕ) : seed (n+1) = seed n ∪ deviations (pick (seed n)) S := rfl
  have hmono : Monotone seed := monotone_nat_of_le_succ fun n => by
    rw [hsuc]
    exact Finset.subset_union_left
  have hsub (n : ℕ) : seed n ⊆ S := by
    induction n with
    | zero => exact hK0
    | succ n ih => rw [hsuc]; exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hzero (n : ℕ) : K0 ⊆ seed n := hmono (Nat.zero_le n)
  have hcard (n : ℕ) : (seed n).card ≤ K0.card+n*r := by
    induction n with
    | zero => change K0.card ≤ _; simp
    | succ n ih =>
      obtain ⟨hg,hfit,_⟩ := hpick (seed n) (hsub n)
      have hfit0 : Fits (pick (seed n)) K0 := fun x y hp => hfit x y (hzero n hp)
      have hb := hbound _ hg hfit0
      rw [hsuc]
      exact (Finset.card_union_le _ _).trans (by rw [Nat.succ_mul]; omega)
  let K := seed 4
  let D (i : Fin 4) := deviations (pick (seed i.val)) S
  have hDK (i : Fin 4) : D i ⊆ K := by
    have h1 : D i ⊆ seed (i.val+1) := by rw [hsuc]; exact Finset.subset_union_right
    exact h1.trans (hmono (by omega : i.val+1 ≤ 4))
  have hpair {i j : Fin 4} {p : X × Bool} (hi : p ∈ D i) (hj : p ∈ D j) : i = j := by
    have help (a b : Fin 4) (hab : a.val < b.val) (ha : p ∈ D a) (hb : p ∈ D b) : False := by
      have h1 : D a ⊆ seed (a.val+1) := by rw [hsuc]; exact Finset.subset_union_right
      have h2 := hmono (by omega : a.val+1 ≤ b.val)
      have hp := (h1.trans h2) ha
      have hh := (hpick (seed b.val) (hsub b.val)).2.1 p.1 p.2 hp
      exact (Finset.mem_filter.mp hb).2 hh.symm
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (help i j h hi hj).elim
    · exact Fin.ext h
    · exact (help j i h hj hi).elim
  have hchoose (i : Fin 4) : ∃ f ∈ pool K, deviations f S = D i := by
    obtain ⟨hg,hgfit,hmax⟩ := hpick (seed i.val) (hsub i.val)
    obtain ⟨f,hf,he⟩ := (hpool K).2.1 (pick (seed i.val)) hg
    have hfH := (hpool K).1 hf
    have hseedK : seed i.val ⊆ K := hmono (by omega : i.val ≤ 4)
    have hfFit := trace_fit_transfer he hseedK hgfit
    have hle := hmax f hfH hfFit
    have hDsub : D i ⊆ deviations f S := by
      intro p hp
      obtain ⟨hpS,hpg⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS,Ne.symm (trace_mistake_transfer he (hDK i hp) (Ne.symm hpg))⟩
    exact ⟨f,hf,(Finset.eq_of_subset_of_card_le hDsub hle).symm⟩
  choose f hf hfe using hchoose
  refine ⟨K,hsub 4,hcard 4,?_⟩
  by_cases hE : ∃ i, D i = ∅
  · obtain ⟨i,hi⟩ := hE
    apply weakLaw_of_fitting_row (hf i)
    intro x y hp
    by_contra hn
    have hmem : (x,y) ∈ deviations (f i) S := Finset.mem_filter.mpr ⟨hp,Ne.symm hn⟩
    rw [hfe i,hi] at hmem
    exact Finset.notMem_empty _ hmem
  · have hfinj : Function.Injective f := by
      intro i j he
      obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hE ⟨i,h⟩)
      have hj : p ∈ D j := by rw [← hfe i,he,hfe j] at hp; exact hp
      have hi : p ∈ D i := by rw [← hfe j,← he,hfe i] at hj; exact hj
      exact hpair hi hj
    let C := Finset.univ.image f
    have hCc : C.card = 4 := by rw [Finset.card_image_of_injective _ hfinj,Finset.card_univ,Fintype.card_fin]
    have hCP : C ⊆ pool K := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact hf i
    have hCn : C.Nonempty := Finset.card_pos.mp (by omega)
    refine weakLaw_of_subpool hCP hCn ?_
    intro p hp
    have hbad : (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro g hg j hj
      obtain ⟨hgC,hgn⟩ := Finset.mem_filter.mp hg
      obtain ⟨hjC,hjn⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hjC
      have hgi : p ∈ D i := by
        rw [← hfe i]
        exact Finset.mem_filter.mpr ⟨hp,Ne.symm hgn⟩
      have hgj : p ∈ D k := by
        rw [← hfe k]
        exact Finset.mem_filter.mpr ⟨hp,Ne.symm hjn⟩
      exact congrArg f (hpair hgi hgj)
    have hsum : (C.filter (fun g => g p.1 = p.2)).card + (C.filter (fun g => g p.1 ≠ p.2)).card = C.card :=
      Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1 = p.2)
    omega

/-- Consequently every subclass of bounded-support functions has the same
linear 4d weak trace seed, for any fixed trace system, not just the full
downward-closed class. -/
theorem subclass_smallSupport_weak_trace (d : ℕ) {H : Set (X → Bool)}
    (hH : H ⊆ SampleCompression.DimensionHalving.SmallSupport X d)
    {pool : Sample X → Finset (X → Bool)} (hpool : IsTraceSystem H pool)
    {S : Sample X} (hS : Realizable H S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 4*d ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  let P := SampleCompression.DimensionHalving.positives S
  have hP : P ⊆ S := Finset.filter_subset _ _
  have hPc : P.card ≤ d :=
    SampleCompression.DimensionHalving.support_positive_card (hH ht) htfit
  have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    exact (htfit p.1 p.2 hp).symm.trans (he.symm ▸ htfit q.1 q.2 hq)
  have hB : ∀ g ∈ H, Fits g P → (deviations g S).card ≤ d-P.card := by
    intro g hg hfit
    let B := deviations g S
    have hBS : B ⊆ S := Finset.filter_subset _ _
    have hdis : Disjoint P B := by
      apply Finset.disjoint_left.mpr
      intro p hp hb
      exact (Finset.mem_filter.mp hb).2 ((hfit p.1 p.2 hp).symm)
    have hall : ∀ p ∈ P ∪ B, g p.1 = true := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (hfit p.1 p.2 hp).trans (Finset.mem_filter.mp hp).2
      · have hp' := Finset.mem_filter.mp hp
        have hfalse : p.2 = false := by
          cases he : p.2
          · rfl
          · exact (hp'.2 ((hfit p.1 p.2 (Finset.mem_filter.mpr ⟨hp'.1,he⟩)).symm)).elim
        cases hgx : g p.1 <;> simp_all
    have hS' : P ∪ B ⊆ S := Finset.union_subset hP hBS
    have hc := hH hg ((P∪B).image Prod.fst) (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact hall p hp)
    rw [Finset.card_image_of_injOn (hinj.mono (by exact hS')),Finset.card_union_of_disjoint hdis] at hc
    change B.card ≤ d-P.card
    omega
  obtain ⟨K,hK,hKc,hlaw⟩ := weak_trace_of_bounded_version_errors hpool ⟨target,ht,htfit⟩ hP hB
  exact ⟨K,hK, hKc.trans (by omega),hlaw⟩

#print axioms weak_trace_of_bounded_version_errors
#print axioms subclass_smallSupport_weak_trace
end SampleCompression.SeedResearch

