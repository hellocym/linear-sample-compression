import SampleCompressionRateTestLoss

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

variable {Y : Type} [Fintype Y] [Nonempty Y] {d : ℕ} {H : Set (Y → Bool)}

/-- A fixed proper consistent learning rule trained on 64d iid
positions has at least one test coordinate with accuracy above 4/5. -/
lemma one_test (hd : VCAtMost H d) (hp : 0 < d) (b : Y → Bool)
    (g : (Fin (64*d) → Y) → Y → Bool) (hg : ∀ u, g u ∈ H)
    (ht : ∀ u i, g u (u i) = b (u i)) :
    ∃ y : Y, 4/5 ≤ avg (fun u => bit (g u y = b y)) := by
  let reward := fun u y => if g u y = b y then (1:ℚ) else 2
  have pos (u) : 0 ≤ avg (reward u) :=
    avg_nonneg fun y => by unfold reward; split <;> norm_num
  have lt := test_score hp _ pos (Exchange.bound_pairs hd b g hg ht)
  rw [avg_swap reward] at lt
  obtain ⟨y,hy⟩ := avg_exists (fun y => avg fun u => reward u y)
  refine ⟨y,?_⟩
  have pt (u) : reward u y + bit (g u y = b y) = 2 := by
    by_cases e : g u y = b y <;> norm_num [reward,bit,e]
  have eq := avg_congr pt
  rw [avg_add,avg_const] at eq
  linarith

/-- The training rule is unchanged. Only the distribution on its
individual observations changes. -/
theorem all_tests (hd : VCAtMost H d) (hp : 0 < d) (b : Y → Bool)
    (g : (Fin (64*d) → Y) → Y → Bool) (hg : ∀ u, g u ∈ H)
    (ht : ∀ u i, g u (u i) = b (u i)) :
    ∃ p : Y → ℕ, (∑ i, p i) = 32*(64*d)*Fintype.card Y ∧
      ∀ y, 3/4 ≤ draws p (fun u => bit (g u y = b y)) := by
  refine equilibrium (m := 64*d) (by omega) (fun y u => bit (g u y = b y))
    (fun _ _ => bit_pos _) ?_
  intro p pos
  have ne : Nonempty (Positions p) := Fintype.card_pos_iff.mp (by rw [count]; exact pos)
  let pi := fun j : Positions p => j.1
  let G := fun u : Fin (64*d) → Positions p => g (pi ∘ u) ∘ pi
  obtain ⟨z,hz⟩ := one_test (pullback_vcAtMost hd pi) hp (b ∘ pi) G
    (fun u => ⟨_,hg _,rfl⟩) (fun u i => ht (pi ∘ u) i)
  exact ⟨z.1,Nat.zero_lt_of_lt z.2.isLt,hz⟩

#print axioms one_test
#print axioms all_tests

end Resampling

end
end SampleCompression.SeedResearch.Rate
