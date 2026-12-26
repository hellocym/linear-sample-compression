import SampleCompressionExchangeActive

/-! Project a tree when every point that still has two answers
is visible inside a given set of coordinates. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y R : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k : ℕ} {Z : Set X} {S : Set Y}

theorem Branch.project (e : Y → X) (ht : Branch Z k H)
    (visible : ∀ x ∈ Z, ∀ f ∈ H, ∀ g ∈ H, f x ≠ g x → ∃ y ∈ S, e y = x)
    (rows : ∀ f ∈ H, f ∘ e ∈ J) : Branch S k J := by
  induction k generalizing H J with
  | zero =>
    obtain ⟨f,hf⟩ := ht
    exact ⟨_,rows f hf⟩
  | succ k ih =>
    obtain ⟨x,hx,tree⟩ := ht
    obtain ⟨f,hf,ef⟩ := (tree false).nonempty
    obtain ⟨g,hg,eg⟩ := (tree true).nonempty
    obtain ⟨y,hy,rfl⟩ := visible x hx f hf g hg (by simp [ef,eg])
    refine ⟨y,hy,fun b => ih (tree b) ?_ ?_⟩
    · exact fun u hu p hp q hq => visible u hu p hp.1 q hq.1
    exact fun p hp => ⟨rows p hp.1,hp.2⟩

theorem Branch.count (ht : Branch Z k H) (u : R → X → Bool) (D : Finset R)
    (cover : ∀ f ∈ H, ∃ r ∈ D, u r = f) : 2^k ≤ D.card := by
  induction k generalizing D H with
  | zero =>
    obtain ⟨f,hf⟩ := ht
    obtain ⟨r,hr,_⟩ := cover _ hf
    exact Finset.card_pos.mpr ⟨r,hr⟩
  | succ k ih =>
    obtain ⟨x,_,tree⟩ := ht
    let A (b) := D.filter fun r => u r x = b
    have le (b) : 2^k ≤ (A b).card := by
      apply ih (tree b)
      rintro f ⟨hf,he⟩
      obtain ⟨r,hr,rfl⟩ := cover _ hf
      exact ⟨r,Finset.mem_filter.mpr ⟨hr,he⟩,rfl⟩
    have ds : Disjoint (A false) (A true) := by
      apply Finset.disjoint_left.mpr
      intro r hr he
      exact Bool.false_ne_true ((Finset.mem_filter.mp hr).2.symm.trans
        (Finset.mem_filter.mp he).2)
    have sub : A false ∪ A true ⊆ D :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [pow_succ,mul_two]
    exact (Nat.add_le_add (le false) (le true)).trans
      ((Finset.card_union_of_disjoint ds).symm.le.trans (Finset.card_le_card sub))

def PositivePeels (H : Set (X → Bool)) (k : ℕ) :=
  ∀ Z : Set X, Z.Nonempty → ∃ x ∈ Z, ¬ Branch Z k (side H x true)

theorem PositivePeels.compress (h : PositivePeels H k) (hk : 0 < k) : Compressible H k := by
  apply peel_bound hk
  intro Z _ ne
  obtain ⟨x,hx,kill⟩ := h Z ne
  exact ⟨x,hx,true,kill⟩

lemma PositivePeels.at_image (h : PositivePeels J k) (e : Y → X) (ne : (e ⁻¹' Z).Nonempty)
    (rows : ∀ y, e y ∈ Z → ∀ f ∈ H, f (e y) = true → f ∘ e ∈ J)
    (visible : ∀ y, e y ∈ Z → ∀ f ∈ H, f (e y) = true → ∀ g ∈ H, g (e y) = true →
      ∀ x ∈ Z, f x ≠ g x → x ∈ Set.range e) :
    ∃ x ∈ Z, ¬ Branch Z k (side H x true) := by
  obtain ⟨y,hy,kill⟩ := h _ ne
  refine ⟨e y,hy,fun ht => kill (ht.project e ?_ ?_)⟩
  · rintro x hx f ⟨hf,ef⟩ g ⟨hg,eg⟩ diff
    obtain ⟨u,rfl⟩ := visible _ hy _ hf ef _ hg eg _ hx diff
    exact ⟨u,hx,rfl⟩
  exact fun f hf => ⟨rows _ hy _ hf.1 hf.2,hf.2⟩

#print axioms Branch.project
#print axioms Branch.count
#print axioms PositivePeels.at_image

end SampleCompression.SeedResearch.Exchange
