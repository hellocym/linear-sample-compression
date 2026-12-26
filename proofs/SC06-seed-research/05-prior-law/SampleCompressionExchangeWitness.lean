import SampleCompressionExchangeBound

/-! A necessary condition for failure on an arbitrary domain.
A small list need only cover one pair of possible next labels per state.
The rows may be improper and their VC bound may depend on the anchor. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {k : ℕ} {F : Finset (Sample X)}

def Large (F : Finset (Sample X)) (k : ℕ) :=
  ∀ T ∈ F, ∀ B ⊆ T, ∀ (G : Finset (X → Bool)) (d r L : ℕ), 0 < d →
    Replies (↑G : Set (X → Bool)) F B →
    VCAtMost (↑G : Set (X → Bool)) d →
    B.card + 32*d*r + 6*L ≤ k → 2^(r*L) < G.card

theorem Core.large [Fintype X] {H : Set (X → Bool)} (h : Core H k F) : Large F k := by
  intro T ht B hb G d r L hp hr hv hs
  exact core_size hv hp (reply_core h ht hb hr) (by omega)

theorem witness {H : Set (X → Bool)} (hn : ¬ Compressible H k) :
    ∃ A : Finset X, ∃ F, Core (Compactness.Restrict H A) k F ∧ Large F k := by
  by_contra! bad
  apply hn
  apply Compactness.compressible_of_finite_restrictions
  intro A
  exact compress (fun F h => bad A F h h.large)

#print axioms full_replies
#print axioms witness

end SampleCompression.SeedResearch.Exchange
