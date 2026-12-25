import SampleCompressionWeightedTailGap

/-! Slice-shattering and genuinely joint dimension descent. -/
namespace SampleCompression.SeedResearch

universe u
variable {X : Type u}

def labelSlice (H : Set (X → Bool)) (x : X) (b : Bool) : Set (X → Bool) :=
  {h | h ∈ H ∧ h x = b}

def labelVersion (H : Set (X → Bool)) (F : Finset X) (a : X → Bool) :
    Set (X → Bool) := {h | h ∈ H ∧ ∀ x ∈ F, h x = a x}

def maxBlock (H : Set (X → Bool)) (S U : Finset X) (r : ℕ) : Prop :=
  U ⊆ S ∧ U.card = r ∧ Shatters H U

def sliceBad (H : Set (X → Bool)) (U : Finset X) (a : X → Bool) (x : X) : Prop :=
  ¬ Shatters (labelSlice H x (a x)) U

lemma shatters_class_mono {H G : Set (X → Bool)} {U : Finset X}
    (hHG : H ⊆ G) (h : Shatters H U) : Shatters G U := by
  intro b
  obtain ⟨g,hg,hfit⟩ := h b
  exact ⟨g,hHG hg,hfit⟩

lemma shatters_point_mono {H : Set (X → Bool)} {U V : Finset X}
    (hUV : U ⊆ V) (h : Shatters H V) : Shatters H U := by
  intro b
  obtain ⟨g,hg,hfit⟩ := h b
  exact ⟨g,hg,fun x hx => hfit x (hUV hx)⟩

/-- Both label slices shattering the same block permits adding the point. -/
theorem two_slices_shatter_insert [DecidableEq X] {H : Set (X → Bool)} {U : Finset X} {x : X}
    (h0 : Shatters (labelSlice H x false) U)
    (h1 : Shatters (labelSlice H x true) U) :
    Shatters H (insert x U) := by
  classical
  intro b
  by_cases hb : b x = true
  · obtain ⟨g,hg,hfit⟩ := h1 b
    refine ⟨g,hg.1,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hg.2.trans hb.symm
    · exact hfit y hy
  · have hb' : b x = false := by cases h : b x <;> simp_all
    obtain ⟨g,hg,hfit⟩ := h0 b
    refine ⟨g,hg.1,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hg.2.trans hb'.symm
    · exact hfit y hy

/-- A shattered slice cannot contain its fixed coordinate in its block. -/
lemma fixed_point_not_mem {H : Set (X → Bool)} {U : Finset X} {x : X} {b : Bool}
    (h : Shatters (labelSlice H x b) U) : x ∉ U := by
  intro hx
  obtain ⟨g,hg,hfit⟩ := h (fun _ => !b)
  have he : b = !b := hg.2.symm.trans (hfit x hx)
  cases b <;> cases he

/-- Rank upper bound restricted to sample domain. -/
def RestrictedRankAtMost (H : Set (X → Bool)) (S : Finset X) (r : ℕ) : Prop :=
  ∀ U : Finset X, U ⊆ S → Shatters H U → U.card ≤ r

theorem exclusive_max_slices {H : Set (X → Bool)} {S U : Finset X} {r : ℕ}
    {x : X} (hrad : RestrictedRankAtMost H S r) (hU : maxBlock H S U r)
    (hx : x ∈ S) (h0 : Shatters (labelSlice H x false) U) :
    ¬ Shatters (labelSlice H x true) U := by
  classical
  intro h1
  have hnot := fixed_point_not_mem h0
  have hcard := hrad (insert x U) (Finset.insert_subset hx hU.1)
    (two_slices_shatter_insert h0 h1)
  rw [Finset.card_insert_of_notMem hnot,hU.2.1] at hcard
  omega

noncomputable def sliceDecoder (H : Set (X → Bool)) (U : Finset X) : X → Bool :=
  by classical exact fun x => if Shatters (labelSlice H x true) U then true else false

/-- Canonical candidate uses only H and U, not sample labels. -/
theorem slice_decoder_correct_of_good {H : Set (X → Bool)} {S U : Finset X}
    {r : ℕ} {a : X → Bool} {x : X} (hrad : RestrictedRankAtMost H S r)
    (hU : maxBlock H S U r) (hx : x ∈ S)
    (hgood : Shatters (labelSlice H x (a x)) U) :
    sliceDecoder H U x = a x := by
  classical
  cases he : a x with
  | false =>
    rw [he] at hgood
    have h1 := exclusive_max_slices hrad hU hx hgood
    simp [sliceDecoder,h1]
  | true =>
    rw [he] at hgood
    simp [sliceDecoder,hgood]

/-- A joint killing set may be strictly cheaper than hitting every singleton-bad set. -/
theorem joint_block_descent {H : Set (X → Bool)} {S F : Finset X}
    {r : ℕ} {a : X → Bool} (hrad : RestrictedRankAtMost H S r)
    (hpos : 0 < r)
    (hkill : ∀ U, maxBlock H S U r → ¬ Shatters (labelVersion H F a) U) :
    RestrictedRankAtMost (labelVersion H F a) S (r-1) := by
  intro U hUS hU
  have hu := shatters_class_mono (show labelVersion H F a ⊆ H from fun _ h => h.1) hU
  have hc := hrad U hUS hu
  by_contra hn
  have he : U.card = r := by omega
  exact hkill U ⟨hUS,he,hu⟩ hU

/-- The singleton-slice transversal is one sufficient certificate for joint killing. -/
theorem singleton_transversal_descent {H : Set (X → Bool)} {S F : Finset X}
    {r : ℕ} {a : X → Bool} (hrad : RestrictedRankAtMost H S r)
    (hpos : 0 < r)
    (htrans : ∀ U, maxBlock H S U r → ∃ y ∈ F, sliceBad H U a y) :
    RestrictedRankAtMost (labelVersion H F a) S (r-1) := by
  apply joint_block_descent hrad hpos
  intro U hU hsh
  obtain ⟨y,hy,hbad⟩ := htrans U hU
  exact hbad (shatters_class_mono (show labelVersion H F a ⊆ labelSlice H y (a y) from
    fun _ h => ⟨h.1,h.2 y hy⟩) hsh)

/-- Joint block killing is exactly a cover of one pattern's witnesses
by sample-point disagreement sets. No singleton need kill a block. -/
theorem joint_kill_iff_witness_cover {H : Set (X → Bool)} {F U : Finset X}
    {a : X → Bool} :
    (¬ Shatters (labelVersion H F a) U) ↔
    ∃ b : X → Bool, ∀ g ∈ H, (∀ x ∈ U,g x=b x) → ∃ y ∈ F,g y≠a y := by
  classical
  constructor
  · intro h
    unfold Shatters at h
    push Not at h
    obtain ⟨b,hb⟩ := h
    refine ⟨b,?_⟩
    intro g hg hfit
    by_contra! hno
    obtain ⟨x,hx,hne⟩ := hb g ⟨hg,hno⟩
    exact hne (hfit x hx)
  · rintro ⟨b,hb⟩ hsh
    obtain ⟨g,hg,hfit⟩ := hsh b
    obtain ⟨y,hy,hbad⟩ := hb g hg.1 hfit
    exact hbad (hg.2 y hy)

#print axioms joint_kill_iff_witness_cover

#print axioms two_slices_shatter_insert
#print axioms slice_decoder_correct_of_good
#print axioms joint_block_descent
#print axioms singleton_transversal_descent

end SampleCompression.SeedResearch
