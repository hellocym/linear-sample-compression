import SampleCompressionSupportRate

/-! A gate-independent composition bound on the original input
domain. No auxiliary test queries or extension of X are assumed. -/
namespace SampleCompression.SeedResearch.Support
open Probe SideInformation
open scoped Classical
variable {I X : Type} [Fintype I] {E : X → Finset I} {w : I → ℚ} {d r : ℕ}
variable {G : I → Set (X → Bool)} {gate : X → (I → Bool) → Bool}

noncomputable def remove (E : X → Finset I) (F : Finset X) (x : X) :=
  if x ∈ F then ∅ else E x

theorem residual (h : Cheap E w d) (hr : 0 < r) (hl : ∀ i, Compressible (G i) r)
    (gate : X → (I → Bool) → Bool) :
    SideCompressible (Model E gate G) (r*(2*d)) (14*(r*d)) := by
  refine side_by_count h.active ?_ hl gate
  intro D K hk
  exact list_by_bits (h.pay hk hr _ (choices_affordable K))

omit [Fintype I] in
lemma outside (F : Finset X) (E : X → Finset I) (gate : X → (I → Bool) → Bool)
    (f : I → X → Bool) {x : X} (hx : x ∉ F) :
    combine (remove E F) gate f x = combine E gate f x := by
  simp only [combine,remove,ite_eq_right hx]

omit [Fintype I] in
lemma restore {k : ℕ} (F : Finset X) (h : Compressible (Model (remove E F) gate G) k) :
    Compressible (Model E gate G) (F.card+k) := by
  obtain ⟨e,u,he⟩ := h
  let keep (S : Sample X) := S.filter fun p => p.1 ∈ F
  let rest (S : Sample X) := S.filter fun p => p.1 ∉ F
  let out (K : Sample X) (x : X) :=
    if x ∈ F then decide ((x,true) ∈ K) else u (rest K) x
  refine ⟨fun S => keep S ∪ e (rest S),out,?_⟩
  rintro S ⟨_,⟨f,hf,rfl⟩,fit⟩
  have real : Realizable (Model (remove E F) gate G) (rest S) := by
    refine ⟨_,⟨f,hf,rfl⟩,?_⟩
    intro x b hx
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hx
    exact (outside F E gate f hx).trans (fit _ _ hs)
  obtain ⟨hs,hc,hu⟩ := he _ real
  have hsub : keep S ∪ e (rest S) ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (hs.trans (Finset.filter_subset _ _))
  have eq : rest (keep S ∪ e (rest S)) = e (rest S) := by
    ext p
    constructor
    · intro hp
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
      exact (Finset.mem_union.mp h1).resolve_left (fun h => h2 (Finset.mem_filter.mp h).2)
    exact fun hp => Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ hp,(Finset.mem_filter.mp (hs hp)).2⟩
  have ck : (keep S).card ≤ F.card := by
    have sub : keep S ⊆ F.image (fun x => (x,combine E gate f x)) := by
      rintro ⟨x,b⟩ hx
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨x,h2,Prod.ext rfl (fit _ _ h1)⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  refine ⟨hsub,(Finset.card_union_le _ _).trans (Nat.add_le_add ck hc),?_⟩
  intro x b hx
  unfold out
  by_cases hin : x ∈ F
  · rw [ite_eq_left hin]
    cases b with
    | true => exact decide_eq_true (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hin⟩))
    | false =>
      apply decide_eq_false
      intro hit
      exact Bool.false_ne_true ((fit _ _ hx).symm.trans (fit _ _ (hsub hit)))
  rw [ite_eq_right hin,eq]
  exact hu _ _ (Finset.mem_filter.mpr ⟨hx,hin⟩)

/-- The only global hypothesis is the support incidence bound.
All Boolean gates and all r-point compressible factors are allowed. -/
theorem compress (hd : Bound E d) (hr : 0 < r) (hl : ∀ i, Compressible (G i) r)
    (gate : X → (I → Bool) → Bool) :
    Compressible (Model E gate G) (64*(r*d)) := by
  obtain ⟨F,z,hf,hz,hp,hx⟩ := split hd
  have cheap : Cheap (remove E F) z d := by
    refine ⟨hz,hp,fun x => ?_⟩
    unfold remove
    split
    · norm_num [cost]
    exact hx x (by assumption)
  have side := residual cheap hr hl gate
  by_cases he : d = 0
  · subst d
    simp only [mul_zero] at side ⊢
    exact compressible_mono (restore F (zeroBits side)) (by omega)
  have h := restore F (eliminate_all FiniteTransport.bit_elimination side)
  apply compressible_mono h
  have le : d ≤ r*d := by simpa using Nat.mul_le_mul_right d hr
  rw [show r*(2*d) = 2*(r*d) by ring]
  omega

#print axioms residual
#print axioms restore
#print axioms compress

end SampleCompression.SeedResearch.Support
