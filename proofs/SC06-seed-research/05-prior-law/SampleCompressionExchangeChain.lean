import SampleCompressionExchangeSparse

/-! Greedy conditioning. Keep a labeled anchor untouched, and pay
one point for each geometrically decreasing step. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {D : Finset X} {x : X}
variable {k r : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

lemma branches (H : Set (X → Bool)) (D : Finset X) (x : X) :
    tr {g | g ∈ H ∧ g x = false} D + tr {g | g ∈ H ∧ g x = true} D =
      tr H D + tr (either H D x) D := by
  let F (b : Bool) := patterns D {g | g ∈ H ∧ g x = b}
  have un : F false ∪ F true = patterns D H := by
    ext U
    simp only [F,Finset.mem_union,realizes,Set.mem_ofPred_eq]
    constructor
    · rintro (⟨g,⟨hg,_⟩,rfl⟩ | ⟨g,⟨hg,_⟩,rfl⟩) <;> exact ⟨g,hg,rfl⟩
    rintro ⟨g,hg,rfl⟩
    cases h : g x
    · exact Or.inl ⟨g,⟨hg,h⟩,rfl⟩
    exact Or.inr ⟨g,⟨hg,h⟩,rfl⟩
  have inter : F false ∩ F true = patterns D (either H D x) := by
    ext U
    simp only [F,Finset.mem_inter,realizes,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨f,⟨hf,h0⟩,rfl⟩,⟨g,⟨hg,h1⟩,eq⟩⟩
      refine ⟨f,⟨hf,fun b => ?_⟩,rfl⟩
      cases b
      · exact ⟨f,hf,h0,rfl⟩
      exact ⟨g,hg,h1,eq⟩
    rintro ⟨g,⟨_,h⟩,rfl⟩
    obtain ⟨f,hf,h0,e0⟩ := h false
    obtain ⟨u,hu,h1,e1⟩ := h true
    exact ⟨⟨f,⟨hf,h0⟩,e0⟩,⟨u,⟨hu,h1⟩,e1⟩⟩
  unfold tr
  rw [← un,← inter]
  exact (Finset.card_union_add_card_inter (F false) (F true)).symm

lemma version_insert (H : Set (X → Bool)) (B : Sample X) (x : X) (b : Bool) :
    version H (insert (x,b) B) = {g | g ∈ version H B ∧ g x = b} := by
  ext g
  constructor
  · rintro ⟨hg,fit⟩
    exact ⟨⟨hg,fun _ _ e => fit _ _ (Finset.mem_insert_of_mem e)⟩,
      fit x b (Finset.mem_insert_self _ _)⟩
  rintro ⟨⟨hg,fit⟩,he⟩
  refine ⟨hg,fun y c hc => ?_⟩
  rcases Finset.mem_insert.mp hc with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact he
  exact fit _ _ h

lemma tr_pos (hv : Realizable H V) (hb : B ⊆ V) (D : Finset X) :
    1 ≤ tr (version H B) D := by
  obtain ⟨g,hg,he⟩ := below hv hb
  exact Finset.card_pos.mpr ⟨_,mem_patterns D (show g ∈ version H B from ⟨hg,he⟩)⟩

lemma tr_power (H : Set (X → Bool)) (D : Finset X) : tr H D ≤ 2^D.card :=
  (Finset.card_le_card (Finset.filter_subset _ D.powerset)).trans_eq (Finset.card_powerset D)

def Retains (H : Set (X → Bool)) (F : Finset (Sample X)) (A B : Sample X) :=
  ∀ W ∈ F, A ⊆ W → B ⊆ W → ∀ p ∈ W, p ∉ A → p ∉ B →
    3*tr (version H B) (dom A) < 4*tr (version H (insert p B)) (dom A)

theorem stabilize (h : Core H k F) (hv : V ∈ F) (ha : A ⊆ V) (hb : B ⊆ V)
    (dis : Disjoint A B) (budget : 3^r * tr (version H B) (dom A) < 4^r) :
    ∃ W ∈ F, A ⊆ W ∧ ∃ C ⊆ W, Disjoint A C ∧ C.card < B.card+r ∧ Retains H F A C := by
  induction r generalizing V B with
  | zero =>
    have ht := tr_pos (h.legal _ hv).1 hb (dom A)
    simp only [pow_zero,one_mul] at budget
    omega
  | succ r ih =>
    by_cases ok : Retains H F A B
    · exact ⟨V,hv,ha,B,hb,dis,by omega,ok⟩
    unfold Retains at ok
    push Not at ok
    obtain ⟨W,hw,aw,bw,p,hp,np,nb,low⟩ := ok
    have bd : 3^r * tr (version H (insert p B)) (dom A) < 4^r := by
      apply Nat.lt_of_mul_lt_mul_left (a := 4)
      rw [mul_left_comm 4]
      apply lt_of_le_of_lt (Nat.mul_le_mul_left _ low)
      rw [pow_succ,pow_succ, mul_assoc, mul_comm (4^r)] at budget
      exact budget
    have ds : Disjoint A (insert p B) :=
      Finset.disjoint_left.mpr (fun y hy he => (Finset.mem_insert.mp he).elim
        (fun e => np (e ▸ hy)) (Finset.disjoint_left.mp dis hy))
    obtain ⟨Z,hz,az,C,cz,ac,small,ret⟩ :=
      ih hw aw (Finset.insert_subset hp bw) ds bd
    rw [Finset.card_insert_of_notMem nb] at small
    exact ⟨Z,hz,az,C,cz,ac,by omega,ret⟩

theorem stable (h : Core H k F) (hv : V ∈ F) (ha : A ⊆ V) (pos : 0 < A.card) :
    ∃ W ∈ F, A ⊆ W ∧ ∃ C ⊆ W, Disjoint A C ∧ C.card < 3*A.card ∧ Retains H F A C := by
  have ac := dom_card (below (h.legal _ hv).1 ha)
  have bd : 3^(3*A.card) * tr (version H ∅) (dom A) < 4^(3*A.card) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (tr_power _ _))
    rw [ac,pow_mul,pow_mul (4:ℕ),← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) pos.ne'
  simpa only [Finset.card_empty,zero_add] using
    stabilize h hv ha (Finset.empty_subset _) (by simp) bd

#print axioms stable

end SampleCompression.SeedResearch.Exchange
