import SampleCompressionAdaptiveFiber

/-! Pure primal VC dimension cannot in general serve as a rank that drops
in every disagreement fiber of a single baseline function. The two
selector branches are d-cubes on disjoint coordinate blocks. -/
namespace SampleCompression.SeedResearch

abbrev SelectorDomain (d : ℕ) := Option (Bool×Fin d)

def selectorRow {d : ℕ} (a : Bool) (v : Fin d → Bool) : SelectorDomain d → Bool
  | none => a
  | some (b,i) => if b=a then v i else false

def SelectorClass (d : ℕ) : Set (SelectorDomain d → Bool) :=
  {g | ∃ a v,g=selectorRow a v}

theorem selectorClass_vc (d : ℕ) (hd : 0<d) : VCAtMost (SelectorClass d) d := by
  classical
  intro A hA
  by_cases hn : none∈A
  · have hsub : A⊆{none} := by
      intro x hx
      cases x with
      | none => simp
      | some p =>
        rcases p with ⟨b,i⟩
        let lab (x : SelectorDomain d) : Bool := if x=none then !b else true
        obtain ⟨g,⟨a,v,rfl⟩,hfit⟩ := hA lab
        have ha : a=!b := by simpa [selectorRow,lab] using hfit none hn
        have hne : b≠a := by rw [ha]; cases b <;> decide
        have hh := hfit (some (b,i)) hx
        simp [selectorRow,lab,hne] at hh
    have hcard := Finset.card_le_card hsub
    have hcard' : A.card≤1 := by simpa using hcard
    omega
  · obtain ⟨g,⟨a,v,rfl⟩,hfit⟩ := hA (fun _ => true)
    let B := Finset.univ.image (fun i : Fin d => (some (a,i) : SelectorDomain d))
    have hsub : A⊆B := by
      intro x hx
      cases x with
      | none => exact (hn hx).elim
      | some p =>
        rcases p with ⟨b,i⟩
        have he : b=a := by
          by_contra hne
          have hh := hfit (some (b,i)) hx
          simp [selectorRow,hne] at hh
        subst b
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem selectorFiber_shatters (d : ℕ) (base : SelectorDomain d → Bool) :
    ∃ A : Finset (SelectorDomain d),A.card=d ∧
      Shatters (DisagreementFiber (SelectorClass d) base none) A := by
  classical
  let a := !base none
  let c (i : Fin d) : SelectorDomain d := some (a,i)
  let A := Finset.univ.image c
  refine ⟨A,?_,?_⟩
  · have hc : Function.Injective c := by
      intro i j he
      exact (Prod.mk.inj (Option.some.inj he)).2
    rw [Finset.card_image_of_injective _ hc,Finset.card_univ,Fintype.card_fin]
  · intro b
    let v (i : Fin d) := b (c i)
    refine ⟨selectorRow a v,⟨⟨a,v,rfl⟩,?_⟩,?_⟩
    · change a≠base none
      dsimp [a]
      cases base none <;> decide
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      change selectorRow a v (some (a,i))=v i
      simp [selectorRow]

/-- For every fixed baseline there is a disagreement fiber with the full
primal VC dimension. In fact the selector coordinate works for all baselines. -/
theorem no_uniform_fiber_vc_drop (d : ℕ) (hd : 0<d) :
    VCAtMost (SelectorClass d) d ∧
      ∀ base : SelectorDomain d → Bool,
        ¬ VCAtMost (DisagreementFiber (SelectorClass d) base none) (d-1) := by
  refine ⟨selectorClass_vc d hd,?_⟩
  intro base h
  obtain ⟨A,he,hsh⟩ := selectorFiber_shatters d base
  have hh := h A hsh
  omega

#print axioms selectorClass_vc
#print axioms selectorFiber_shatters
#print axioms no_uniform_fiber_vc_drop
end SampleCompression.SeedResearch
