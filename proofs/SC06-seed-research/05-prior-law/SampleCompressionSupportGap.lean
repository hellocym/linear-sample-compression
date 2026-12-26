import SampleCompressionSupportExtremal

/-! All coordinates are essential at every input for both models.
Even with the same local classes, their VC dimensions can differ arbitrarily. -/
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X : Type} [Fintype X]

def full (X : Type) [Fintype X] (_ : X) : Finset (Option X) := Finset.univ

def binary (X : Type) (_ : Option X) := ConstantClass X

def sensitive {I : Type} (f : Table X I) :=
  ∀ x i, ∃ v w : I → Bool, (∀ j, j ≠ i → v j = w j) ∧ f x v ≠ f x w

noncomputable def conjunction (_ : X) (z : Option X → Bool) : Bool :=
  decide (∀ i, z i = true)

noncomputable def toggle (x : X) (z : Option X → Bool) : Bool :=
  if z none then !(decide (∀ y, z (some y) = true)) else z (some x)

lemma gates : sensitive (conjunction (X := X)) ∧ sensitive (toggle (X := X)) := by
  constructor
  · intro x i
    refine ⟨fun _ => true,fun j => decide (j ≠ i),fun j hj => by simp [hj],?_⟩
    simp [conjunction]
  intro x i
  refine ⟨fun _ => true,fun j => decide (j ≠ i),fun j hj => by simp [hj],?_⟩
  cases i <;> simp [toggle]

theorem gap (X : Type) [Fintype X] :
    rank (full X) 1 = Fintype.card X ∧
    Model (full X) conjunction (binary X) = ConstantClass X ∧
    Shatters (Model (full X) toggle (binary X)) Finset.univ := by
  have sh : Shatters (Model (full X) toggle (binary X)) Finset.univ := by
    intro b
    let v (i : Option X) := Option.elim i false b
    refine ⟨_,⟨fun i _ => v i,fun i => ⟨v i,fun _ => rfl⟩,rfl⟩,?_⟩
    intro x _
    simp [combine,full,toggle,v]
  refine ⟨?_,?_,sh⟩
  · apply le_antisymm
    · exact Nat.find_min' (bounded _ _) (fun _ S _ => Finset.card_le_univ S)
    let a (_ : X) (_ : Option X) := (0 : Fin 1)
    let f (x : X) (z : Option X × Fin 1 → Bool) := z (some x,0)
    have h : Shatters (Model (copies (full X) a) f (fun _ => ConstantClass X)) Finset.univ := by
      intro b
      let v (i : Option X × Fin 1) := Option.elim i.1 false b
      refine ⟨_,⟨fun i _ => v i,fun i => ⟨v i,fun _ => rfl⟩,rfl⟩,?_⟩
      intro x _
      simp [combine,f,mem_copies,full,a,v]
    simpa only [Finset.card_univ] using
      rank_spec (full X) 1 a _ (model_dense (fun _ => constantClass_vc_one _) h)
  ext g
  constructor
  · rintro ⟨v,hv,rfl⟩
    choose c hc using hv
    refine ⟨decide (∀ i, c i = true),fun x => ?_⟩
    simp [combine,full,conjunction,hc]
  rintro ⟨b,hb⟩
  refine ⟨fun _ _ => b,fun _ => ⟨b,fun _ => rfl⟩,?_⟩
  funext x
  simp [combine,full,conjunction,hb]

#print axioms gates
#print axioms gap

end SampleCompression.SeedResearch.Support
