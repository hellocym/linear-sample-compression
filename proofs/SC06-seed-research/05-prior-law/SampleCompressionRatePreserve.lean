import SampleCompressionRateSimulate

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {X : Type} {A : ℕ → Type} [∀ t, Fintype (A t)]

/-- Simultaneous simulation with a separately chosen set of correction
points. The same decoder works at every stage. -/
theorem parallel (g : ∀ t, (A t → X × Bool) → X → Bool)
    (hs : ∀ t, SymmetricRule (g t)) (k : ℕ → ℕ) (inj : Function.Injective k)
    (big : ∀ t, Fintype.card (A t) ≤ k t) :
    ∃ R : Sample X → X → Bool, ∀ t, ∀ S : Sample X, (∃ f, Fits f S) →
      ∀ u : A t → X × Bool, (∀ i, u i ∈ S) →
      ∀ C : Sample X, C ⊆ S → C.card + Fintype.card (A t) ≤ k t →
      ∃ U : Sample X, U ⊆ S ∧ U.card ≤ 16*k t+2 ∧
        ∀ x ∈ S, (x ∈ C ∨ g t u x.1 = x.2) → R U x.1 = x.2 := by
  have pick (n : ℕ) (T : Sample X) :
      ∃ D : TwoKeys.Msg (2*n) → X → Bool, ∀ t, k t = n →
        ∀ u : A t → X × Bool, (∀ i, u i ∈ T) → T.card ≤ n → ∃ j, D j = g t u := by
    by_cases h : ∃ t, k t = n
    · obtain ⟨t,rfl⟩ := h
      obtain ⟨D,ok⟩ := menu_at (big t) _ (hs t) T
      refine ⟨D,fun i eq => ?_⟩
      obtain rfl := inj eq
      exact ok
    exact ⟨fun _ _ => false,fun i e => False.elim (h ⟨i,e⟩)⟩
  choose D ok using pick
  obtain ⟨R,dec⟩ := simulate (fun n T j => patch (fun _ => D n T j) T)
  refine ⟨R,?_⟩
  rintro t S ⟨f,hf⟩ u valid C cs small
  let T := C ∪ Finset.univ.image u
  have sz : T.card ≤ k t := (Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (Finset.card_image_le.trans Finset.card_univ.le) _).trans small)
  have sub : T ⊆ S := by
    apply Finset.union_subset cs
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact valid i
  obtain ⟨j,eq⟩ := ok (k t) T t rfl u
    (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i))) sz
  let B := S.filter (fun x => x ∈ T ∨ g t u x.1 = x.2)
  have bs : B ⊆ S := Finset.filter_subset _ _
  have tb : T ⊆ B := fun _ hx => Finset.mem_filter.mpr ⟨sub hx,Or.inl hx⟩
  have rb : Realizable Set.univ B := ⟨f,Set.mem_univ _,fun x y hy => hf x y (bs hy)⟩
  have er : errors (D (k t) T j) B ⊆ T := by
    rw [eq]
    intro x hx
    obtain ⟨hb,ne⟩ := Finset.mem_filter.mp hx
    exact (Finset.mem_filter.mp hb).2.resolve_right ne
  obtain ⟨U,us,card,fit⟩ := dec (k t) B T tb sz j (patch_errors rb tb _ er)
  exact ⟨U,us.trans bs,card,fun x hx h => fit _ _ (Finset.mem_filter.mpr
    ⟨hx,h.imp_left (fun m => Finset.mem_union_left _ m)⟩)⟩

#print axioms parallel

end Resampling

end
end SampleCompression.SeedResearch.Rate
