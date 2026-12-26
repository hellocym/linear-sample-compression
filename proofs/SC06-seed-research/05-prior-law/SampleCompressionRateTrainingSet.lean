import SampleCompressionRateBallot

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

/-! Use the upstream finite-message conversion only on those partial
samples which are already covered. Consequently every previously
correct prediction on the original sample can be preserved. -/
variable {X A : Type} [Fintype A] {k b : ℕ}

theorem keep_correct (hc : Fintype.card A ≤ 2^b) (hp : 0 < k+b)
    (D : Sample X → A → X → Bool) :
    ∃ R : Sample X → X → Bool, ∀ S : Sample X, (∃ f, Fits f S) →
      ∀ T : Sample X, T ⊆ S → T.card ≤ k → ∀ j : A,
      ∃ U : Sample X, U ⊆ S ∧ U.card ≤ 9*k+3*b+3 ∧
        ∀ x ∈ S, D T j x.1 = x.2 → R U x.1 = x.2 := by
  let _ : LinearOrder X := WellOrderingRel.isWellOrder.linearOrder
  let P := fun (T : Sample X) (j : A) => patch (fun _ => D T j) T
  let Q := fun S : Sample X => ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧
    ∃ j : A, TwoKeys.Correct (P T j) S
  let F := fun S : Sample X => patch (fun _ _ => false) S
  have first : ∀ S, Q S → ∃ U : Sample X, U ⊆ S ∧ U.card = S.card ∧
      (U = S ∨ U.card % 4 = 3) ∧ TwoKeys.Correct (F U) S := by
    rintro S ⟨T,_,_,j,ok⟩
    have h : Realizable Set.univ S := ⟨P T j,Set.mem_univ _,fun x y hb => ok (x,y) hb⟩
    refine ⟨S,Finset.Subset.rfl,rfl,Or.inl rfl,?_⟩
    rintro ⟨x,y⟩ hy
    exact verbatim (fun _ _ => false) h x y hy
  obtain ⟨num,E,R,rule⟩ := TwoKeys.unordered (X := X) hc hp Q (fun S => S.card)
    F P first (fun _ h => h)
  refine ⟨R,?_⟩
  rintro S ⟨f,hf⟩ T sub sz j
  let B := S.filter (fun x => x ∈ T ∨ D T j x.1 = x.2)
  have bs : B ⊆ S := Finset.filter_subset _ _
  have tb : T ⊆ B := fun _ hx => Finset.mem_filter.mpr ⟨sub hx,Or.inl hx⟩
  have rb : Realizable Set.univ B := ⟨f,Set.mem_univ _,fun x y hy => hf x y (bs hy)⟩
  have er : errors (D T j) B ⊆ T := by
    intro x hx
    obtain ⟨hb,ne⟩ := Finset.mem_filter.mp hx
    exact (Finset.mem_filter.mp hb).2.resolve_right ne
  have good := patch_errors rb tb (D T j) er
  have qb : Q B := ⟨T,tb,sz,j,fun x hx => good x.1 x.2 hx⟩
  obtain ⟨key,card,fit⟩ := rule B qb
  exact ⟨E B,key.trans bs,card.trans ((min_le_right _ _).trans ((min_le_right _ _).trans num)),
    fun x hx ok => fit x (Finset.mem_filter.mpr ⟨hx,Or.inr ok⟩)⟩

#print axioms keep_correct

end Resampling

end
end SampleCompression.SeedResearch.Rate
