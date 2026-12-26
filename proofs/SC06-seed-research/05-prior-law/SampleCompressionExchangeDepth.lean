import SampleCompressionExchangeSurvival

/-! The recursive weight test already implies the star test.
The two tests together can hold at arbitrary depth in VC dimension two. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {k : ℕ}

lemma TestNode.fork {P Q : Set (X → Bool) → Prop}
    (h : TestNode H k P) (ih : ∀ J, P J → Q J) : Fork H k Q := by
  obtain ⟨T,ht,_,_,x,hx,mv⟩ := h (fun _ => 1)
  let F := ({V | mass H (fun _ => 1) T ≤ mass H (fun _ => 1) V} : Set (Sample X)).toFinset
  have mm : Move H F T x := by
    refine ⟨hx,fun b => ⟨(mv b).1,fun p hp => ?_⟩⟩
    exact Set.mem_toFinset.mpr ((mv b).2.1 p hp)
  have hm : ∀ V ∈ F, (version H T).toFinset.card ≤ (version H V).toFinset.card := by
    intro V hv
    simpa [F,mass] using hv
  exact ⟨dom T,(dom_card ht.1).trans ht.2,x,fresh_out hx Finset.Subset.rfl,
    star_of_min mm hm,fun b => ih _ (mv b).2.2⟩

theorem Tests.forks (h : Tests k H) : ForkTree k H := by
  induction k generalizing H with
  | zero => exact TestNode.fork h (fun _ _ => trivial)
  | succ k ih => exact TestNode.fork h (fun _ h => ih h)

end SampleCompression.SeedResearch.Exchange

namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

lemma unit_passes : Passes (Set.univ : Set (Unit → Bool)) 0 := by
  intro X _ H e h w
  obtain ⟨f,hf,_⟩ := h.up (fun _ => false) (Set.mem_univ _)
  refine ⟨∅,⟨⟨f,hf,by simp [Fits]⟩,rfl⟩,by simp,by simp,e (),by simp [Fresh],fun b => ?_⟩
  obtain ⟨g,hg,eq⟩ := h.up (fun _ => b) (Set.mem_univ _)
  refine ⟨⟨g,hg,?_⟩,by simp,trivial⟩
  intro x c hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hx)
  exact congrFun eq ()

lemma unit_thin : Thin (Set.univ : Set (Unit → Bool)) := by
  intro x y z
  refine ⟨false,true,false,fun f _ h => ?_⟩
  cases x; cases y
  exact Bool.false_ne_true ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj (Prod.mk.inj h).2).1)

lemma Passes.self {J : Set (Y → Bool)} [Fintype Y] {n : ℕ} (h : Passes J n) :
    Tests n J :=
  h (e := Function.Embedding.refl Y) ⟨fun _ hh => hh,fun f hf => ⟨f,hf,rfl⟩⟩

#print axioms Tests.forks

end SampleCompression.SeedResearch.Exchange.Block
