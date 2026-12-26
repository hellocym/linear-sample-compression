import SampleCompressionExchangePaths
import SampleCompressionProductTrace

/-! Two independent copies pass the recursive tests even after
one arbitrary label has been fixed. Ordinary compression still
needs at most eight points, independently of all test depths. -/
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

variable {H : Set (X → Bool)} {J : Set (Y → Bool)} {m n : ℕ}

theorem product_bound (h : Compressible H m) (j : Compressible J n) :
    Compressible (ProductClass H J) (m+n) := by
  obtain ⟨e,d,ok⟩ := h
  obtain ⟨a,b,good⟩ := j
  refine ⟨fun S => mergeSamples (e (leftSample S)) (a (rightSample S)),
    fun T => Sum.elim (d (leftSample T)) (b (rightSample T)),?_⟩
  rintro S ⟨_,⟨f,hf,g,hg,rfl⟩,fit⟩
  have l : Realizable H (leftSample S) := ⟨f,hf,fun x c hx =>
    fit _ _ (leftSample_mem.mp hx)⟩
  have r : Realizable J (rightSample S) := ⟨g,hg,fun x c hx =>
    fit _ _ (rightSample_mem.mp hx)⟩
  obtain ⟨le,lc,lf⟩ := ok _ l
  obtain ⟨re,rc,rf⟩ := good _ r
  refine ⟨merge_subset le re,(merge_card _ _).trans (Nat.add_le_add lc rc),?_⟩
  simp only [merge_left,merge_right]
  rintro (x|y) c hx
  · exact lf _ _ (leftSample_mem.mpr hx)
  exact rf _ _ (rightSample_mem.mpr hx)

lemma all_branch [Fintype Y] {J : Set (Y → Bool)} {m : ℕ} (h : Tests m J) :
    Branch Set.univ (m+1) J := by
  induction m generalizing J with
  | zero =>
    obtain ⟨T,_,_,_,x,_,mv⟩ := h (fun _ => 0)
    refine ⟨x,Set.mem_univ _,fun b => ?_⟩
    obtain ⟨f,hf,fit⟩ := (mv b).1
    exact ⟨f,hf,fit _ _ (Finset.mem_insert_self _ _)⟩
  | succ m ih =>
    obtain ⟨T,_,_,_,x,_,mv⟩ := h (fun _ => 0)
    refine ⟨x,Set.mem_univ _,fun b => ?_⟩
    have eq : side J x b = version J {(x,b)} := by
      ext f
      simp [side,version,Fits]
    rw [eq]
    exact ih (mv b).2.2


lemma product_pass [Fintype X] (h : Passes H n) (hz : zeroRow _ ∈ H) :
    Tests n (ProductClass H H) := by
  apply h (e := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩)
  constructor
  · rintro _ ⟨g,hg,_,_,rfl⟩
    exact hg
  intro g hg
  exact ⟨_,⟨g,hg,_,hz,rfl⟩,rfl⟩

lemma product_side [Fintype X] (h : Passes H n) (hv : Varies H)
    (x : X ⊕ X) (b : Bool) : Tests n (side (ProductClass H H) x b) := by
  rcases x with x|x
  · obtain ⟨f,hf,fit⟩ := hv x b
    apply h (e := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩)
    constructor
    · rintro _ ⟨⟨_,_,g,hg,rfl⟩,_⟩
      exact hg
    intro g hg
    exact ⟨_,⟨⟨f,hf,g,hg,rfl⟩,fit⟩,rfl⟩
  obtain ⟨f,hf,fit⟩ := hv x b
  apply h (e := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩)
  constructor
  · rintro _ ⟨⟨g,hg,_,_,rfl⟩,_⟩
    exact hg
  intro g hg
  exact ⟨_,⟨⟨g,hg,f,hf,rfl⟩,fit⟩,rfl⟩

theorem two_copies (k : ℕ) : ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)),
    VCAtMost H 4 ∧ Compressible H 8 ∧ ¬ Peels H (k+1) ∧
      ∀ n ≤ k, Tests n H ∧ ∀ x b, Tests n (side H x b) := by
  obtain ⟨X,inst,H,hv,hz,varies,hp,peel⟩ := joint_examples k
  let _ := inst
  have comp := peel.compress (by decide)
  refine ⟨X ⊕ X,inferInstance,ProductClass H H,product_vcAtMost hv.vc hv.vc,
    product_bound comp comp,?_,fun n hn =>
      ⟨product_pass (hp _ hn) hz,product_side (hp _ hn) varies⟩⟩
  intro h
  obtain ⟨x,_,_⟩ := all_branch (Passes.self (hp _ le_rfl))
  obtain ⟨u,_,b,out⟩ := h Set.univ (Set.toFinite _) ⟨Sum.inl x,Set.mem_univ _⟩
  exact out (all_branch (product_side (hp _ le_rfl) varies u b))

#print axioms product_bound
#print axioms two_copies

end SampleCompression.SeedResearch.Exchange.Block
