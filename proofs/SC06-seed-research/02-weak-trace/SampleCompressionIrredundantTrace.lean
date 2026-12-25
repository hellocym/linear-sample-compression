import SampleCompressionPullbackTrace

/-! SC06-E: it is sufficient to study finite classes with no two identical
evaluation columns. This exact reduction holds for the stronger robust
trace target, with no change to the seed constant. -/
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

/-- Surjective pullbacks preserve VC upper bounds in the reverse direction. -/
theorem vc_of_surjective_pullback {G : Set (Y → Bool)} {d : ℕ}
    (pi : X → Y) (hpi : Function.Surjective pi)
    (h : VCAtMost (PullbackClass G pi) d) : VCAtMost G d := by
  classical
  let s (y : Y) : X := Classical.choose (hpi y)
  have hs (y : Y) : pi (s y) = y := Classical.choose_spec (hpi y)
  have hinj : Function.Injective s := fun a b he =>
    (hs a).symm.trans ((congrArg pi he).trans (hs b))
  let e : Y ↪ X := ⟨s,hinj⟩
  intro A hA
  have hsh : Shatters (PullbackClass G pi) (A.map e) := by
    intro b
    obtain ⟨g,hg,hfit⟩ := hA (b ∘ s)
    refine ⟨g ∘ pi,⟨g,hg,rfl⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change g (pi (s y)) = b (s y)
    rw [hs]
    exact hfit y hy
  simpa only [Finset.card_map] using h (A.map e) hsh

def IrredundantColumns (H : Set (X → Bool)) : Prop :=
  ∀ x y : X, (∀ g ∈ H, g x = g y) → x = y

def evalColumn (H : Set (X → Bool)) (x : X) : (↥H → Bool) :=
  fun g => g.val x

abbrev ColumnDomain (H : Set (X → Bool)) := ↥(Set.range (evalColumn H))

def columnMap (H : Set (X → Bool)) (x : X) : ColumnDomain H :=
  ⟨evalColumn H x,⟨x,rfl⟩⟩

def ColumnClass (H : Set (X → Bool)) : Set (ColumnDomain H → Bool) :=
  {g | g ∘ columnMap H ∈ H}

theorem columnMap_surj (H : Set (X → Bool)) : Function.Surjective (columnMap H) := by
  rintro ⟨y,⟨x,rfl⟩⟩
  exact ⟨x,rfl⟩

theorem column_pullback_eq (H : Set (X → Bool)) :
    PullbackClass (ColumnClass H) (columnMap H) = H := by
  ext h
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact hg
  · intro hh
    let g (y : ColumnDomain H) : Bool := y.val ⟨h,hh⟩
    have he : g ∘ columnMap H = h := rfl
    refine ⟨g,?_,he.symm⟩
    change g ∘ columnMap H ∈ H
    rw [he]
    exact hh

theorem column_irredundant (H : Set (X → Bool)) : IrredundantColumns (ColumnClass H) := by
  intro a b he
  apply Subtype.ext
  funext g
  let f (y : ColumnDomain H) : Bool := y.val g
  have hf : f ∈ ColumnClass H := by
    change (fun x => g.val x) ∈ H
    exact g.property
  exact he f hf

theorem column_vcAtMost {H : Set (X → Bool)} {d : ℕ} (h : VCAtMost H d) :
    VCAtMost (ColumnClass H) d :=
  vc_of_surjective_pullback (columnMap H) (columnMap_surj H)
    ((column_pullback_eq H).symm ▸ h)

/-- Main robust target restricted to irredundant finite column domains. -/
def FiniteIrredundantRobustTrace : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → IrredundantColumns H → RobustWeakTrace H (A*d)

def FiniteRobustTrace : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → RobustWeakTrace H (A*d)

theorem robust_trace_iff_irredundant : FiniteRobustTrace.{u} ↔ FiniteIrredundantRobustTrace.{u} := by
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨A,fun X hX H d hd0 hd _ => hA X hX H d hd0 hd⟩
  · rintro ⟨A,hA⟩
    refine ⟨A,?_⟩
    intro X hX H d hd0 hd
    have hFinite : Finite (ColumnDomain H) := Finite.of_surjective (columnMap H) (columnMap_surj H)
    have hh := hA (ColumnDomain H) hFinite (ColumnClass H) d hd0 (column_vcAtMost hd) (column_irredundant H)
    have hp := robust_weak_trace_pullback hh (columnMap H)
    simpa only [column_pullback_eq] using hp

theorem linear_of_irredundant_robust (h : FiniteIrredundantRobustTrace.{u}) :
    LinearSampleCompression.{u} := by
  obtain ⟨A,hA⟩ := robust_trace_iff_irredundant.mpr h
  apply linear_of_finite_selectable_trace
  refine ⟨A,?_⟩
  intro X hX H d hd0 hd
  have hpool := tracePool_is_system H
  exact ⟨tracePool H,hpool,hA X hX H d hd0 hd (tracePool H) hpool⟩

#print axioms column_pullback_eq
#print axioms robust_trace_iff_irredundant
#print axioms linear_of_irredundant_robust
end SampleCompression.SeedResearch

