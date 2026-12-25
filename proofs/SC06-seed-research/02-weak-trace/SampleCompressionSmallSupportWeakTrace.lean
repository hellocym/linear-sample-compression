import SampleCompressionVCOneWeakTrace
import SampleCompressionDimensionHalving

/-! SC06-E: an explicit weak-trace construction in every dimension for the
bounded-support class. Four disjoint saturated supports force true
representatives and spread their errors across disjoint blocks. -/
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving
universe u
variable {X : Type u}

lemma trace_eq_label {K : Sample X} {p : X × Bool} {f g : X → Bool}
    (he : correctPoints f K = correctPoints g K) (hp : p ∈ K) : f p.1 = g p.1 := by
  by_cases hg : g p.1 = p.2
  · have hm : p ∈ correctPoints g K := Finset.mem_filter.mpr ⟨hp,hg⟩
    rw [← he] at hm
    exact (Finset.mem_filter.mp hm).2.trans hg.symm
  · have hf := trace_mistake_transfer he hp hg
    exact SampleCompression.VCOne.bool_other _ _ _ hf hg

lemma saturated_support_unique [DecidableEq X] {d : ℕ} {W : Finset X} {g : X → Bool}
    (hg : g ∈ SmallSupport X d) (hW : W.card = d)
    (htrue : ∀ x ∈ W, g x = true) : ∀ x, g x = decide (x ∈ W) := by
  classical
  intro x
  by_cases hx : x ∈ W
  · simp [hx,htrue x hx]
  · have hn : g x ≠ true := by
      intro ht
      have hfit : ∀ y ∈ insert x W, g y = true := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ht
        · exact htrue y hy
      have hc := hg (insert x W) hfit
      rw [Finset.card_insert_of_notMem hx,hW] at hc
      omega
    cases h : g x <;> simp_all

theorem smallSupport_weak_trace (d : ℕ) {pool : Sample X → Finset (X → Bool)}
    (hpool : IsTraceSystem (SmallSupport X d) pool) {S : Sample X}
    (hS : Realizable (SmallSupport X d) S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 4*d ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  let P := positives S
  let N := S.filter (fun p => p.2 = false)
  have hP : P ⊆ S := Finset.filter_subset _ _
  have hN : N ⊆ S := Finset.filter_subset _ _
  have hPc : P.card ≤ d := support_positive_card ht htfit
  have hPN : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro p hp hn
    have hh := (Finset.mem_filter.mp hp).2
    have hh' := (Finset.mem_filter.mp hn).2
    rw [hh] at hh'
    contradiction
  have hSN : P ∪ N = S := by
    ext p
    simp only [Finset.mem_union,P,N,positives,Finset.mem_filter]
    cases p.2 <;> simp
  let m := d-P.card
  have hsum : P.card+m = d := by dsimp [m]; omega
  have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    have hh := htfit p.1 p.2 hp
    have hh' := htfit q.1 q.2 hq
    exact hh.symm.trans (he.symm ▸ hh')
  have make (B : Sample X) (hB : B ⊆ N) (hBc : B.card = m)
      (K : Sample X) (hBK : P ∪ B ⊆ K) :
      ∃ f ∈ pool K, ∀ x, f x = decide (x ∈ (P ∪ B).image Prod.fst) := by
    let W := (P ∪ B).image Prod.fst
    have hPS : P ∪ B ⊆ S := Finset.union_subset hP (hB.trans hN)
    have hWc : W.card = d := by
      rw [Finset.card_image_of_injOn (hinj.mono (by exact hPS)),
        Finset.card_union_of_disjoint (hPN.mono_right hB),hBc,hsum]
    let g (x : X) := decide (x ∈ W)
    have hg : g ∈ SmallSupport X d := by
      intro A hA
      have hAW : A ⊆ W := by intro x hx; simpa [g] using hA x hx
      exact (Finset.card_le_card hAW).trans_eq hWc
    obtain ⟨f,hf,he⟩ := (hpool K).2.1 g hg
    have hfH := (hpool K).1 hf
    have hfW : ∀ x ∈ W, f x = true := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      have hpK : p ∈ K := hBK hp
      rw [trace_eq_label he hpK]
      exact decide_eq_true hx
    exact ⟨f,hf,saturated_support_unique hfH hWc hfW⟩
  by_cases hmzero : m=0
  · obtain ⟨f,hf,he⟩ := make ∅ (Finset.empty_subset _) (by simp [hmzero]) P (by simp)
    refine ⟨P,hP,by omega,weakLaw_of_fitting_row hf ?_⟩
    intro x y hp
    rw [he]
    simp only [Finset.union_empty]
    cases y
    · have hn : x ∉ P.image Prod.fst := by
        intro hx
        obtain ⟨p,hp',he⟩ := Finset.mem_image.mp hx
        have he' : p = (x,false) := hinj (hP hp') hp he
        rw [he'] at hp'
        have hh := (Finset.mem_filter.mp hp').2
        contradiction
      simp [hn]
    · have hx : x ∈ P.image Prod.fst := Finset.mem_image.mpr ⟨(x,true),Finset.mem_filter.mpr ⟨hp,rfl⟩,rfl⟩
      simp [hx]
  · by_cases hnsmall : N.card ≤ 4*m
    · obtain ⟨f,hf,he⟩ := (hpool S).2.1 target ht
      have hSc : S.card ≤ 4*d := by
        rw [← hSN,Finset.card_union_of_disjoint hPN]
        omega
      exact ⟨S,Finset.Subset.rfl,hSc,weakLaw_of_fitting_row hf
        (trace_fit_transfer he Finset.Subset.rfl htfit)⟩
    · obtain ⟨E,hEN,hEc⟩ := Finset.exists_subset_card_eq (show 4*m ≤ N.card by omega)
      let e : Fin 4 × Fin m ≃ ↥E := Fintype.equivOfCardEq (by simp [hEc])
      let B (i : Fin 4) : Sample X := Finset.univ.image (fun j : Fin m => (e (i,j)).val)
      have hBE (i : Fin 4) : B i ⊆ E := by
        intro p hp
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
        exact (e (i,j)).property
      have hBc (i : Fin 4) : (B i).card = m := by
        have hi : Function.Injective (fun j : Fin m => (e (i,j)).val) := by
          intro j k hjk
          exact congrArg Prod.snd (e.injective (Subtype.ext hjk))
        rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
      have hBi {i j : Fin 4} {p : X × Bool} (hi : p ∈ B i) (hj : p ∈ B j) : i = j := by
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hi
        obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hj
        exact congrArg Prod.fst (e.injective (Subtype.ext (ha.trans hb.symm)))
      let K := P ∪ E
      have hKS : K ⊆ S := Finset.union_subset hP (hEN.trans hN)
      have hKc : K.card ≤ 4*d := (Finset.card_union_le _ _).trans (by omega)
      have hchoose (i : Fin 4) : ∃ f ∈ pool K, ∀ x, f x = decide (x ∈ (P∪B i).image Prod.fst) :=
        make (B i) ((hBE i).trans hEN) (hBc i) K (Finset.union_subset_union Finset.Subset.rfl (hBE i))
      choose f hf hfe using hchoose
      have hfneg (i : Fin 4) {p : X × Bool} (hp : p ∈ N) : (f i p.1 = true ↔ p ∈ B i) := by
        rw [hfe]
        simp only [decide_eq_true_eq]
        constructor
        · intro hx
          obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp hx
          have hqS : q ∈ S := (Finset.union_subset hP ((hBE i).trans (hEN.trans hN))) hq
          have he := hinj hqS (hN hp) hqp
          subst q
          rcases Finset.mem_union.mp hq with hpP | hpB
          · exact (Finset.disjoint_left.mp hPN hpP hp).elim
          · exact hpB
        · intro hpB
          exact Finset.mem_image.mpr ⟨p,Finset.mem_union_right _ hpB,rfl⟩
      have hfpos (i : Fin 4) {p : X × Bool} (hp : p ∈ P) : f i p.1 = true := by
        rw [hfe]
        exact decide_eq_true (Finset.mem_image.mpr ⟨p,Finset.mem_union_left _ hp,rfl⟩)
      have hfinj : Function.Injective f := by
        intro i j he
        obtain ⟨p,hp⟩ := Finset.card_pos.mp (by rw [hBc]; omega : 0 < (B i).card)
        have hpN := hEN (hBE i hp)
        have hfi := (hfneg i hpN).mpr hp
        rw [he] at hfi
        exact hBi hp ((hfneg j hpN).mp hfi)
      let C := Finset.univ.image f
      have hCc : C.card = 4 := by rw [Finset.card_image_of_injective _ hfinj,Finset.card_univ,Fintype.card_fin]
      have hCP : C ⊆ pool K := by
        intro g hg
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
        exact hf i
      have hCn : C.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨K,hKS,hKc,weakLaw_of_subpool hCP hCn ?_⟩
      intro p hp
      have hbad : (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro g hg j hj
        obtain ⟨hgC,hgn⟩ := Finset.mem_filter.mp hg
        obtain ⟨hjC,hjn⟩ := Finset.mem_filter.mp hj
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgC
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hjC
        have hpp : p ∈ P ∪ N := by rwa [hSN]
        rcases Finset.mem_union.mp hpp with hpP | hpN
        · exact (hgn ((hfpos i hpP).trans (Finset.mem_filter.mp hpP).2.symm)).elim
        · have hb : p.2 = false := (Finset.mem_filter.mp hpN).2
          have hi : f i p.1 = true := by cases he : f i p.1 <;> simp_all
          have hk : f k p.1 = true := by cases he : f k p.1 <;> simp_all
          exact congrArg f (hBi ((hfneg i hpN).mp hi) ((hfneg k hpN).mp hk))
      have hsum' : (C.filter (fun g => g p.1 = p.2)).card + (C.filter (fun g => g p.1 ≠ p.2)).card = C.card :=
        Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1 = p.2)
      omega

#print axioms smallSupport_weak_trace
end SampleCompression.SeedResearch

