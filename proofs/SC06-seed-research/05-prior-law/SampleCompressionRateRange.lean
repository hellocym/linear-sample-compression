import SampleCompressionRateWindow

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {r u a b k n : ℕ}

def Band (u a : ℕ) := u ≤ 2^a ∧ ∀ i < a, 2^i < u

def Tests (H : Set (X → Bool)) (r : ℕ) :=
  ∀ u : ℕ, 16 ≤ u → ∀ a, Band u a →
    ShortCover H (testWeight u) r (testLength u a r)

theorem Covered.tests (h : Covered H r) : Tests H r := by
  intro u hu a _
  have le : 16 ≤ 16*u^2 := by
    have hh := Nat.pow_le_pow_left hu 2
    norm_num at hh
    omega
  obtain ⟨q,hq⟩ := h _ le
  exact ⟨q,fun S hs _ => hq S hs⟩

theorem Tests.covered (h : Tests H r) : Covered H (3*r+1) := by
  intro u hu
  have ex : ∃ i : ℕ, u ≤ 2^i := ⟨u,Nat.lt_two_pow_self.le⟩
  have b : Band u (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ hi => lt_of_not_ge (Nat.find_min ex hi)⟩
  exact test_all hu b.1 (h u hu _ b)

theorem Tests.size (h : Tests H r) (hn : Fintype.card X ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(18*r+b+16)) := by
  rw [show 18*r+b+16 = 6*(3*r+1)+b+10 by omega]
  exact size_bound h.covered hn

theorem joint_tests (hn : 0 < n) (hc : Compressible (Copies H n) k)
    (le : k ≤ r*n) : Tests H r := (power_cover hn hc le).tests

theorem test_or_hard (H : Set (X → Bool)) (r : ℕ) : Tests H r ∨ Hard H r :=
  (cover_or_hard H r).imp_left Covered.tests

#print axioms Covered.tests
#print axioms Tests.covered
#print axioms Tests.size
#print axioms joint_tests
#print axioms test_or_hard

end
end SampleCompression.SeedResearch.Rate
