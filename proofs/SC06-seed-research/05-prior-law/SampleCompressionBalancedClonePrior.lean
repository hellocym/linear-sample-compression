import SampleCompressionClonePrior

/-! A proper, decoder-known repair of the uniform raw prior counterexample.
A single positive point selects the relevant clone group. Uniform weighting
inside the group is safe when it is large, and costs at most two bits of KL
when it is small. All candidates belong to the original class. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem priorWeakLaw_budget_mono {C : Finset (X → Bool)} {S : Sample X}
    {p : (X → Bool) → ℝ} {B B' : ℕ} (h : PriorWeakLaw C S p B) (hBB : B≤B') :
    PriorWeakLaw C S p B' := by
  obtain ⟨hp,hp1,q,hq,hq1,hsupp,hgood,hkl⟩ := h
  have hBB' : (B:ℝ)≤(B':ℝ) := by exact_mod_cast hBB
  exact ⟨hp,hp1,q,hq,hq1,hsupp,hgood,
    hkl.trans (mul_le_mul_of_nonneg_right hBB' (Real.log_nonneg (by norm_num)))⟩

theorem priorWeakLaw_uniform_fitting {C : Finset (X → Bool)} {S : Sample X} {B : ℕ}
    {f : X → Bool} (hf : f∈C) (hfit : Fits f S) (hc : C.card≤2^B) :
    PriorWeakLaw C S (fun _ => 1/(C.card:ℝ)) B := by
  classical
  have hpos : 0<C.card := Finset.card_pos.mpr ⟨f,hf⟩
  have hpos' : 0<(C.card:ℝ) := by exact_mod_cast hpos
  let p (_ : X → Bool) := 1/(C.card:ℝ)
  let q (g : X → Bool) : ℝ := if g=f then 1 else 0
  have hp : ∀ g∈C,0≤p g := fun _ _ => div_nonneg (by norm_num) hpos'.le
  have hp1 : ∑ g∈C,p g=1 := by
    simp only [p,Finset.sum_const,nsmul_eq_mul]
    field_simp
  have hq : ∀ g∈C,0≤q g := by intro g _; by_cases he : g=f <;> simp [q,he]
  have hq1 : ∑ g∈C,q g=1 := by simp [q,hf]
  have hdom : ∀ g∈C,q g≤(2:ℝ)^B*p g := by
    intro g hg
    have hh : (C.card:ℝ)≤(2:ℝ)^B := by exact_mod_cast hc
    by_cases he : g=f
    · simp only [q,he,ite_true,p]
      rw [mul_one_div]
      exact (le_div_iff₀ hpos').mpr (by simpa using hh)
    · simp [q,he,p]
  apply priorWeakLaw_of_domination p q hp hp1 hq hq1 ?_ hdom
  intro z hz
  have hf' : f∈C.filter (fun g => g z.1=z.2) := Finset.mem_filter.mpr ⟨hf,hfit z.1 z.2 hz⟩
  norm_num [q,hf']

noncomputable def balancedClonePool {n : ℕ} {m : Fin n → ℕ}
    (K : Sample (ClonePoint n m)) : Finset (ClonePoint n m → Bool) := by
  classical
  exact if h : ∃ a : CloneIndex n m, K={(Sum.inr a,true)} then
    {cloneRow (Classical.choose h)}
  else if h : ∃ i : Fin n, K={(Sum.inl i,true)} then cloneGroup (m:=m) (Classical.choose h)
  else {fun _ => false}

theorem balancedClonePool_empty {n : ℕ} {m : Fin n → ℕ} :
    balancedClonePool (∅ : Sample (ClonePoint n m))={fun _ => false} := by
  classical
  simp [balancedClonePool]

theorem balancedClonePool_clone {n : ℕ} {m : Fin n → ℕ} (a : CloneIndex n m) :
    balancedClonePool ({(Sum.inr a,true)} : Sample (ClonePoint n m))={cloneRow a} := by
  classical
  have h : ∃ b : CloneIndex n m, ({(Sum.inr a,true)} : Sample (ClonePoint n m))={(Sum.inr b,true)} :=
    ⟨a,rfl⟩
  unfold balancedClonePool
  rw [dite_eq_left h]
  have he := Classical.choose_spec h
  have he' := Sum.inr.inj (Prod.mk.inj (Finset.singleton_inj.mp he)).1
  rw [← he']

theorem balancedClonePool_group {n : ℕ} {m : Fin n → ℕ} (i : Fin n) :
    balancedClonePool ({(Sum.inl i,true)} : Sample (ClonePoint n m))=cloneGroup (m:=m) i := by
  classical
  have hn : ¬∃ a : CloneIndex n m, ({(Sum.inl i,true)} : Sample (ClonePoint n m))={(Sum.inr a,true)} := by
    rintro ⟨a,ha⟩
    exact Sum.inl_ne_inr (Prod.mk.inj (Finset.singleton_inj.mp ha)).1
  have h : ∃ j : Fin n, ({(Sum.inl i,true)} : Sample (ClonePoint n m))={(Sum.inl j,true)} :=
    ⟨i,rfl⟩
  unfold balancedClonePool
  rw [dite_eq_right hn,dite_eq_left h]
  have he := Classical.choose_spec h
  have he' := Sum.inl.inj (Prod.mk.inj (Finset.singleton_inj.mp he)).1
  rw [← he']

theorem balancedClonePool_proper {n : ℕ} {m : Fin n → ℕ}
    (K : Sample (ClonePoint n m)) :
    balancedClonePool K⊆cloneRows n m := by
  classical
  unfold balancedClonePool
  split
  · intro g hg
    rw [Finset.mem_singleton.mp hg]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  · split
    · intro g hg
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
    · intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact Finset.mem_insert_self _ _

theorem singleton_uniform_prior_fits {S : Sample X} {f : X → Bool} {B : ℕ}
    (hfit : Fits f S) :
    PriorWeakLaw ({f} : Finset (X → Bool)) S (fun _ => 1/((( {f} : Finset (X → Bool)).card):ℝ)) B := by
  classical
  have hh : PriorWeakLaw ({f} : Finset (X → Bool)) S (fun _ => 1) B := by
    refine ⟨?_,by simp,fun _ => 1,?_,by simp,?_,?_,?_⟩
    · intro g hg
      norm_num
    · intro g hg
      norm_num
    · intro g hg hp
      norm_num
    · intro z hz
      have he : ({f} : Finset (X → Bool)).filter (fun g => g z.1=z.2)={f} := by
        apply Finset.filter_eq_self.mpr
        intro g hg
        rw [Finset.mem_singleton.mp hg]
        exact hfit z.1 z.2 hz
      rw [he]
      norm_num
    · simp
      exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  simpa only [Finset.card_singleton,Nat.cast_one,div_one] using hh

set_option maxHeartbeats 1500000 in
theorem cloneGroup_uniform_law {n : ℕ} {m : Fin n → ℕ}
    {S : Sample (ClonePoint n m)} {i : Fin n} {target : ClonePoint n m → Bool}
    (htG : target∈cloneGroup (m:=m) i) (hfit : Fits target S)
    (hclone : ∀ a : CloneIndex n m, (Sum.inr a,true)∉S) :
    PriorWeakLaw (cloneGroup (m:=m) i) S
      (fun _ => 1/((cloneGroup (m:=m) i).card:ℝ)) 2 := by
  classical
  let G := cloneGroup (m:=m) i
  change PriorWeakLaw G S (fun _ => 1/(G.card:ℝ)) 2
  by_cases hsmall : G.card≤4
  · exact priorWeakLaw_uniform_fitting (C:=G) (S:=S) (B:=2) (f:=target) htG hfit hsmall
  · have hpos : 0<G.card := Finset.card_pos.mpr ⟨target,htG⟩
    apply priorWeakLaw_budget_mono (B:=0) (B':=2) ?_ (by decide)
    apply priorWeakLaw_uniform_zero hpos
    intro p hp
    have hbad : (G.filter (fun g => g p.1≠p.2)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro g hg f hf
      obtain ⟨hgG,hge⟩ := Finset.mem_filter.mp hg
      obtain ⟨hfG,hfe⟩ := Finset.mem_filter.mp hf
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hgG
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hfG
      rcases p with ⟨x,b⟩
      cases x with
      | inl l =>
        obtain ⟨t,_,htEq⟩ := Finset.mem_image.mp htG
        have htfit := hfit (Sum.inl l) b hp
        rw [← htEq] at htfit
        exact (hge htfit).elim
      | inr a =>
        have hb : b=false := by
          cases b
          · rfl
          · exact (hclone a hp).elim
        have haj : a=(⟨i,j⟩ : CloneIndex n m) := by
          change cloneRow ⟨i,j⟩ (Sum.inr a)≠b at hge
          rw [hb] at hge
          simpa [cloneRow] using hge
        have hak : a=(⟨i,k⟩ : CloneIndex n m) := by
          change cloneRow ⟨i,k⟩ (Sum.inr a)≠b at hfe
          rw [hb] at hfe
          simpa [cloneRow] using hfe
        exact congrArg cloneRow (haj.symm.trans hak)
    have hsum : (G.filter (fun g => g p.1=p.2)).card +
        (G.filter (fun g => g p.1≠p.2)).card=G.card :=
      Finset.card_filter_add_card_filter_not (s := G) (fun g => g p.1=p.2)
    omega

set_option maxHeartbeats 1500000 in
/-- The group-aware prior over the selected group's rows is independent of
multiplicity elsewhere in the class. One labeled seed and radius two suffice
for every sample, even though the raw uniform prior failed at arbitrary r,B. -/
theorem clone_balanced_prior (n : ℕ) (m : Fin n → ℕ) :
    PriorSeedPool (↑(cloneRows n m) : Set (ClonePoint n m → Bool)) 1 2 := by
  classical
  refine ⟨balancedClonePool,fun K _ => 1/((balancedClonePool K).card:ℝ),?_⟩
  intro S hS
  obtain ⟨target,ht,hfit⟩ := hS
  change target ∈ cloneRows n m at ht
  by_cases hclone : ∃ a : CloneIndex n m, (Sum.inr a,true)∈S
  · obtain ⟨a,ha⟩ := hclone
    have he : target=cloneRow a := by
      rcases Finset.mem_insert.mp ht with rfl | ht
      · have hh := hfit (Sum.inr a) true ha
        contradiction
      · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
        have hab : a=b := by simpa [cloneRow] using hfit (Sum.inr a) true ha
        rw [hab]
    refine ⟨{(Sum.inr a,true)},Finset.singleton_subset_iff.mpr ha,by simp,?_⟩
    change PriorWeakLaw (balancedClonePool ({(Sum.inr a,true)} : Sample (ClonePoint n m))) S
      (fun _ => 1/((balancedClonePool ({(Sum.inr a,true)} : Sample (ClonePoint n m))).card:ℝ)) 2
    rw [balancedClonePool_clone]
    apply singleton_uniform_prior_fits
    rw [← he]
    exact hfit
  · by_cases hgroup : ∃ i : Fin n, (Sum.inl i,true)∈S
    · obtain ⟨i,hi⟩ := hgroup
      have htG : target∈cloneGroup (m:=m) i := by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · have hh := hfit (Sum.inl i) true hi
          contradiction
        · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
          have hei : i=a.1 := by simpa [cloneRow] using hfit (Sum.inl i) true hi
          subst i
          exact Finset.mem_image.mpr ⟨a.2,Finset.mem_univ _,by cases a; rfl⟩
      refine ⟨{(Sum.inl i,true)},Finset.singleton_subset_iff.mpr hi,by simp,?_⟩
      change PriorWeakLaw (balancedClonePool ({(Sum.inl i,true)} : Sample (ClonePoint n m))) S
        (fun _ => 1/((balancedClonePool ({(Sum.inl i,true)} : Sample (ClonePoint n m))).card:ℝ)) 2
      rw [balancedClonePool_group]
      exact cloneGroup_uniform_law htG hfit (fun a ha => hclone ⟨a,ha⟩)
    · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
      change PriorWeakLaw (balancedClonePool (∅ : Sample (ClonePoint n m))) S
        (fun _ => 1/((balancedClonePool (∅ : Sample (ClonePoint n m))).card:ℝ)) 2
      rw [balancedClonePool_empty]
      apply singleton_uniform_prior_fits
      intro x b hp
      cases b
      · rfl
      · cases x with
        | inl i => exact (hgroup ⟨i,hp⟩).elim
        | inr a => exact (hclone ⟨a,hp⟩).elim

#print axioms balancedClonePool_proper
#print axioms clone_balanced_prior
end SampleCompression.SeedResearch
