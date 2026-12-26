import SampleCompressionShell

/-! Adaptive binary trees on residual partial samples. No order is stored. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

open scoped Classical

/-- A full adaptive tree starting at T, with fresh queries on each branch.
Only terminal sets have to belong to P. -/
def TestTree (P : Sample X → Prop) : ℕ → Sample X → Prop
  | 0, T => P T
  | n+1, T => ∃ x : X, (x,false) ∉ T ∧ (x,true) ∉ T ∧
      TestTree P n (insert (x,false) T) ∧ TestTree P n (insert (x,true) T)

def TreeCover (H : Set (X → Bool)) (r m : ℕ) : Prop :=
  ∃ P : Sample X → Sample X → Prop, (∀ K, ¬ TestTree (P K) (m+1) ∅) ∧
    ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧
      ∀ T ⊆ S \ K, T.card = m+1 → P K T

/-- The penalty doubles relative to the baseline at each step.
If a node cannot be extended, at least one child cannot be extended. -/
noncomputable def treeScore (P : Sample X → Prop) (n : ℕ) (T : Sample X) : ℝ :=
  2 * 4^T.card - (if TestTree P (n-T.card) T then 0 else 8^T.card)

lemma treeScore_valid {P : Sample X → Prop} {S : Sample X} {m : ℕ}
    (h : ¬ TestTree P (m+1) ∅) (hs : ∀ T ⊆ S, T.card = m+1 → P T) :
    ShellScore (treeScore P (m+1)) S m := by
  refine ⟨by norm_num [treeScore,h],?_,?_⟩
  · intro T _ ht x hf he
    have step : m+1-T.card = (m+1-(T.card+1))+1 := by omega
    have hjoin : TestTree P (m+1-(T.card+1)) (insert (x,false) T) →
        TestTree P (m+1-(T.card+1)) (insert (x,true) T) →
        TestTree P (m+1-T.card) T := by
      intro ha hb
      rw [step,TestTree]
      exact ⟨x,hf,he,ha,hb⟩
    simp only [treeScore,Finset.card_insert_of_notMem hf,Finset.card_insert_of_notMem he,
      pow_succ]
    have hp : (0:ℝ) < 8^T.card := by positivity
    split <;> split <;> split <;> first | linarith | exact False.elim (by tauto)
  intro T hT ht
  have ok : TestTree P (m+1-T.card) T := by
    rw [ht,Nat.sub_self,TestTree]
    exact hs T hT ht
  simp only [treeScore,ite_eq_left ok,sub_zero]
  linarith [show (0:ℝ) < 4^T.card by positivity]

theorem TreeCover.toShell {H : Set (X → Bool)} {r m : ℕ} (h : TreeCover H r m) :
    SeedShell H r m := by
  obtain ⟨P,ht,hp⟩ := h
  refine ⟨fun K => treeScore (P K) (m+1),?_⟩
  intro S hs
  obtain ⟨K,hk,hc,htest⟩ := hp S hs
  exact ⟨K,hk,hc,treeScore_valid (ht K) htest⟩

/-- Ancestors may be witnessed by different samples in different branches.
The same score must work on both. -/
def coveredBy (Z : Sample X → ℝ) (m : ℕ) (T : Sample X) : Prop :=
  ∃ S : Sample X, T ⊆ S ∧ ShellScore Z S m

lemma tree_forces_high {Z : Sample X → ℝ} {m n : ℕ} {T : Sample X}
    (h : TestTree (coveredBy Z m) n T) (hc : T.card + n = m+1) :
    coveredBy Z m T ∧ 4^T.card < Z T := by
  induction n generalizing T with
  | zero =>
    rw [TestTree] at h
    obtain ⟨S,hs,hz⟩ := h
    exact ⟨⟨S,hs,hz⟩, hz.2.2 T hs (by omega)⟩
  | succ n ih =>
    rw [TestTree] at h
    obtain ⟨x,hf,he,ha,hb⟩ := h
    have ca := Finset.card_insert_of_notMem hf
    have cb := Finset.card_insert_of_notMem he
    obtain ⟨⟨S,hsub,hz⟩,h1⟩ := ih ha (by omega)
    have h2 := (ih hb (by omega)).2
    have ts := (Finset.insert_subset_iff.mp hsub).2
    have hs := hz.2.1 T ts (by omega) x hf he
    rw [ca,pow_succ] at h1
    rw [cb,pow_succ] at h2
    exact ⟨⟨S,ts,hz⟩, by linarith⟩

theorem SeedShell.toTreeCover {H : Set (X → Bool)} {r m : ℕ} (h : SeedShell H r m) :
    TreeCover H r m := by
  obtain ⟨Z,hz⟩ := h
  refine ⟨fun K => coveredBy (Z K) m,?_,?_⟩
  · intro K ht
    obtain ⟨⟨_,_,hs⟩,hi⟩ := tree_forces_high ht (by simp)
    simp only [Finset.card_empty,pow_zero] at hi
    exact hi.not_ge hs.1
  intro S hs
  obtain ⟨K,hk,hc,hfit⟩ := hz S hs
  exact ⟨K,hk,hc,fun T ht _ => ⟨S \ K,ht,hfit⟩⟩

theorem tree_iff_shell {H : Set (X → Bool)} {r m : ℕ} :
    TreeCover H r m ↔ SeedShell H r m := ⟨TreeCover.toShell,SeedShell.toTreeCover⟩

def FiniteTreeConstruction : Prop :=
  ∃ a b : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → TreeCover H (a*d) (b*d)

theorem finite_tree_iff_linear :
    FiniteTreeConstruction.{u} ↔ LinearSampleCompression.{u} := by
  rw [← finite_shell_iff_linear]
  simp only [FiniteTreeConstruction,FiniteShellConstruction,tree_iff_shell]

lemma TestTree.transfer {P Q : Sample X → Prop} {m n : ℕ} {T : Sample X}
    (h : TestTree P n T) (hc : T.card + n = m)
    (hp : ∀ U, U.card = m → P U → Q U) : TestTree Q n T := by
  induction n generalizing T with
  | zero =>
    rw [TestTree] at h ⊢
    exact hp T (by omega) h
  | succ n ih =>
    rw [TestTree] at h ⊢
    obtain ⟨x,hf,ht,ha,hb⟩ := h
    exact ⟨x,hf,ht,ih ha (by rw [Finset.card_insert_of_notMem hf]; omega),
      ih hb (by rw [Finset.card_insert_of_notMem ht]; omega)⟩

/-- With no seed the criterion is exactly bounded Littlestone dimension. -/
theorem tree_zero_iff {H : Set (X → Bool)} {m : ℕ} :
    TreeCover H 0 m ↔ ¬ TestTree (Realizable H) (m+1) ∅ := by
  constructor
  · rintro ⟨P,hp,h⟩ ht
    apply hp ∅
    refine ht.transfer (m := m+1) (by simp) ?_
    intro U hu hr
    obtain ⟨K,_,hk,hk'⟩ := h U hr
    have he : K = ∅ := Finset.card_eq_zero.mp (by omega)
    subst K
    exact hk' U (by simp) hu
  intro ht
  refine ⟨fun _ => Realizable H,fun _ => ht,?_⟩
  rintro S ⟨g,hg,hfit⟩
  exact ⟨∅,Finset.empty_subset _,by simp,fun _ hs _ =>
    ⟨g,hg,fun x b hb => hfit x b (Finset.mem_sdiff.mp (hs hb)).1⟩⟩

/-- Direct, unordered compression with no marker bits or constant loss. -/
theorem compress_of_no_tree {H : Set (X → Bool)} {m : ℕ}
    (h : ¬ TestTree (Realizable H) (m+1) ∅) : Compressible H m := by
  let Z := treeScore (Realizable H) (m+1)
  let dec (T : Sample X) := writeKey (shellPredict Z T) T
  have pick : ∀ S, Realizable H S →
      ∃ T : Sample X, T ⊆ S ∧ T.card ≤ m ∧ Fits (dec T) S := by
    intro S hs
    apply shell_correct hs
    apply treeScore_valid h
    obtain ⟨g,hg,hfit⟩ := hs
    intro _ ht _
    exact ⟨g,hg,fun x b hb => hfit x b (ht hb)⟩
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else ∅,dec,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

/-- Each leaf needs a distinct decoder output, even for partial paths. -/
lemma tree_counts {I : Type*} [Fintype I] (g : I → X → Bool)
    {T : Sample X} {n : ℕ} (h : TestTree (fun U => ∃ i, Fits (g i) U) n T) :
    2^n ≤ (Finset.univ.filter (fun i => Fits (g i) T)).card := by
  induction n generalizing T with
  | zero =>
    rw [TestTree] at h
    obtain ⟨i,hi⟩ := h
    rw [pow_zero]
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  | succ n ih =>
    rw [TestTree] at h
    obtain ⟨x,_,_,hf,ht⟩ := h
    let A (b : Bool) := Finset.univ.filter (fun i => Fits (g i) (insert (x,b) T))
    have dis : Disjoint (A false) (A true) := by
      refine Finset.disjoint_left.mpr ?_
      intro i ha hb
      have e := (Finset.mem_filter.mp ha).2 x false (Finset.mem_insert_self _ _)
      have e' := (Finset.mem_filter.mp hb).2 x true (Finset.mem_insert_self _ _)
      exact Bool.false_ne_true (e.symm.trans e')
    have sub (b) : A b ⊆ Finset.univ.filter (fun i => Fits (g i) T) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun x' y hy =>
        (Finset.mem_filter.mp hi).2 x' y (Finset.mem_insert_of_mem hy)⟩
    rw [pow_succ,Nat.mul_two]
    exact (Nat.add_le_add (ih hf) (ih ht)).trans
      ((Finset.card_union_of_disjoint dis).symm.le.trans
        (Finset.card_le_card (Finset.union_subset (sub false) (sub true))))

theorem tree_of_side {H : Set (X → Bool)} {r b : ℕ}
    (h : SideInformation.SideCompressible H r b) : TreeCover H r b := by
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun K U => ∃ j, Fits (dec (K,j)) U,?_,?_⟩
  · intro K ht
    have hb := (tree_counts (fun j => dec (K,j)) ht).trans (Finset.card_le_univ _)
    rw [Fintype.card_fin] at hb
    exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self b)).not_ge hb
  intro S hs
  obtain ⟨hk,hc,hf⟩ := hok S hs
  exact ⟨(enc S).1,hk,hc,fun T ht _ =>
    ⟨(enc S).2,fun x y hy => hf x y (Finset.mem_sdiff.mp (ht hy)).1⟩⟩

#print axioms tree_of_side
#print axioms tree_zero_iff
#print axioms compress_of_no_tree
#print axioms tree_iff_shell
#print axioms finite_tree_iff_linear

end SampleCompression.SeedResearch
