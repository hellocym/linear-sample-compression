import SampleCompression

/-!
Check the formulation against Floyd & Warmuth (1995), pp. 273–274.
The statements below compare definitions. They do not assume the conjecture.
Build SampleCompression.lean first and put its .olean on LEAN_PATH.
-/
namespace SampleCompression.Audit

universe u
variable {X : Type u} {H : Set (X → Bool)} {A : Finset X} {k : ℕ}

/-- Quantify only over labelings of A, as in the trace definition of VC dimension. -/
def LocalShatters (H : Set (X → Bool)) (A : Finset X) : Prop :=
  ∀ b : A → Bool, ∃ f ∈ H, ∀ x : A, f x = b x

theorem shatters_iff_local : Shatters H A ↔ LocalShatters H A := by
  classical
  constructor
  · intro hs b
    obtain ⟨f, hf, he⟩ := hs (fun x => if h : x ∈ A then b ⟨x, h⟩ else false)
    refine ⟨f, hf, fun x => ?_⟩
    simpa only [dite_eq_left x.property] using he x x.property
  · intro hs b
    obtain ⟨f, hf, he⟩ := hs (fun x => b x)
    exact ⟨f, hf, fun x hx => he ⟨x, hx⟩⟩

/-- Use an attained maximum. The empty class attains no natural dimension. -/
def ExactVC (H : Set (X → Bool)) (d : ℕ) : Prop :=
  (∃ A : Finset X, A.card = d ∧ LocalShatters H A) ∧
  ∀ A : Finset X, LocalShatters H A → A.card ≤ d

/-- Require the subset and size constraints even on unrealizable samples. -/
def TotalScheme (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ (enc : Sample X → Sample X) (dec : Sample X → X → Bool),
    ∀ S, enc S ⊆ S ∧ (enc S).card ≤ k ∧
      (∀ f ∈ H, (∀ p ∈ S, f p.1 = p.2) → ∀ p ∈ S, dec (enc S) p.1 = p.2)

theorem compressible_iff_total : Compressible H k ↔ TotalScheme H k := by
  classical
  constructor
  · rintro ⟨enc, dec, ok⟩
    refine ⟨fun S => if Realizable H S then enc S else ∅, dec, fun S => ?_⟩
    by_cases hr : Realizable H S
    · simp only [ite_eq_left hr]
      obtain ⟨hsub, hk, hfit⟩ := ok S hr
      exact ⟨hsub, hk, fun _ _ _ p hp => hfit p.1 p.2 hp⟩
    · simp only [ite_eq_right hr]
      refine ⟨Finset.empty_subset S, Nat.zero_le _, fun f hf hfit => ?_⟩
      exact (hr ⟨f, hf, fun x y hxy => hfit (x, y) hxy⟩).elim
  · rintro ⟨enc, dec, ok⟩
    refine ⟨enc, dec, ?_⟩
    rintro S ⟨f, hf, hfit⟩
    obtain ⟨hsub, hk, he⟩ := ok S
    exact ⟨hsub, hk, fun x y hxy =>
      he f hf (fun p hp => hfit p.1 p.2 hp) (x, y) hxy⟩

def ExactLinear : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ),
    ExactVC H d → TotalScheme H (C * d)

theorem linear_iff_exact : LinearSampleCompression.{u} ↔ ExactLinear.{u} := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun X H d hd => compressible_iff_total.mp
      (hC X H d fun A hs => hd.2 A (shatters_iff_local.mp hs))⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro X H d hd
    induction d with
    | zero => simpa using compress_zero hd
    | succ n ih =>
      by_cases hex : ∃ A : Finset X, A.card = n + 1 ∧ LocalShatters H A
      · exact compressible_iff_total.mpr
          (hC X H (n + 1) ⟨hex, fun A hs => hd A (shatters_iff_local.mpr hs)⟩)
      · have hb : VCAtMost H n := by
          intro A hs
          have hle := hd A hs
          have hne : A.card ≠ n + 1 := fun he => hex ⟨A, he, shatters_iff_local.mp hs⟩
          omega
        obtain ⟨enc, dec, ok⟩ := ih hb
        refine ⟨enc, dec, fun S hr => ?_⟩
        obtain ⟨hsub, hk, hfit⟩ := ok S hr
        exact ⟨hsub, hk.trans (Nat.mul_le_mul_left C (Nat.le_succ n)), hfit⟩

/-- A decoder with no retained points cannot distinguish opposite labels. -/
theorem compress_zero_iff : Compressible H 0 ↔ VCAtMost H 0 := by
  refine ⟨?_, compress_zero⟩
  rintro ⟨enc, dec, ok⟩ A hs
  have same : ∀ f ∈ H, ∀ x, dec ∅ x = f x := by
    intro f hf x
    have hr : Realizable H {(x, f x)} := by
      refine ⟨f, hf, fun y b hy => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hy)
      rfl
    obtain ⟨_, hk, hfit⟩ := ok _ hr
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)] at hfit
    exact hfit _ _ (Finset.mem_singleton_self _)
  obtain ⟨f, hf, ef⟩ := hs (fun _ => false)
  obtain ⟨g, hg, eg⟩ := hs (fun _ => true)
  have hempty : A = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have e : false = true := ((same f hf x).trans (ef x hx)).symm.trans
      ((same g hg x).trans (eg x hx))
    contradiction
  simp [hempty]

#print axioms LinearSampleCompression
#print axioms agree_of_vc_zero
#print axioms compress_zero
#print axioms shatters_iff_local
#print axioms compressible_iff_total
#print axioms linear_iff_exact
#print axioms compress_zero_iff

end SampleCompression.Audit
