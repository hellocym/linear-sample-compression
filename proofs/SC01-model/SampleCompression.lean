import Mathlib.Data.Finset.Card

/-! Labeled sample compression without side information.
The decoder may output a classifier outside H. No computability is assumed. -/
namespace SampleCompression

universe u
variable {X : Type u}

abbrev Sample (X : Type u) := Finset (X × Bool)

def Fits (h : X → Bool) (S : Sample X) : Prop :=
  ∀ x y, (x, y) ∈ S → h x = y

def Realizable (H : Set (X → Bool)) (S : Sample X) : Prop :=
  ∃ h ∈ H, Fits h S

def Shatters (H : Set (X → Bool)) (A : Finset X) : Prop :=
  ∀ b : X → Bool, ∃ h ∈ H, ∀ x ∈ A, h x = b x

def VCAtMost (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ A : Finset X, Shatters H A → A.card ≤ d

def Compressible (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ (encode : Sample X → Sample X) (decode : Sample X → X → Bool),
    ∀ S, Realizable H S →
      encode S ⊆ S ∧ (encode S).card ≤ k ∧ Fits (decode (encode S)) S

/-- Open conjecture. The same C works for every domain, class and bound d. -/
def LinearSampleCompression : Prop :=
  ∃ C : ℕ, ∀ (X : Type u) (H : Set (X → Bool)) (d : ℕ),
    VCAtMost H d → Compressible H (C * d)

theorem agree_of_vc_zero {H : Set (X → Bool)} (hd : VCAtMost H 0)
    {f g : X → Bool} (hf : f ∈ H) (hg : g ∈ H) (x : X) : f x = g x := by
  by_contra hne
  have hs : Shatters H {x} := by
    intro b
    by_cases e : f x = b x
    · exact ⟨f, hf, by simpa using e⟩
    · have eg : g x = b x := by
        cases a : f x <;> cases c : g x <;> cases t : b x <;>
          simp_all
      exact ⟨g, hg, by simpa using eg⟩
  simpa using hd {x} hs

/-- Even an empty class is allowed. The decoder ignores the empty message. -/
theorem compress_zero {H : Set (X → Bool)} (hd : VCAtMost H 0) :
    Compressible H 0 := by
  by_cases hex : ∃ f, f ∈ H
  · obtain ⟨f, hf⟩ := hex
    refine ⟨fun _ => ∅, fun _ => f, ?_⟩
    rintro S ⟨g, hg, hfit⟩
    exact ⟨Finset.empty_subset S, le_rfl, fun x y hxy =>
      (agree_of_vc_zero hd hf hg x).trans (hfit x y hxy)⟩
  · refine ⟨fun _ => ∅, fun _ _ => false, ?_⟩
    rintro S ⟨g, hg, _⟩
    exact (hex ⟨g, hg⟩).elim

end SampleCompression
