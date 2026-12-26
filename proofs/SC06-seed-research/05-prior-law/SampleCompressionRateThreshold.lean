import SampleCompressionRatePadding

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! A fixed required hit probability, allowing a bounded number of
wrong labels on the entire sample. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {k e : ℕ}

def errors (f : X → Bool) (S : Sample X) := S.filter (fun x => f x.1 ≠ x.2)

def Law.near (q : Law X) (S : Sample X) (e : ℕ) :=
  ∑ f, if (errors f S).card ≤ e then q.prob f else 0

def Relaxed (H : Set (X → Bool)) (k e : ℕ) :=
  ∃ q : Sample X → Law X, ∀ S, Realizable H S →
    ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧
      (((S.card / k : ℕ) : ℝ)+2)^k * (q T).near S e ≥ 1

lemma Law.near_nonneg (q : Law X) (S : Sample X) (e : ℕ) : 0 ≤ q.near S e :=
  Finset.sum_nonneg fun f _ => by split; exact q.nonneg f; exact le_rfl

lemma Law.near_zero (q : Law X) (S : Sample X) : q.near S 0 = q.hit S := by
  apply Finset.sum_congr rfl
  intro f _
  have iff : (errors f S).card ≤ 0 ↔ Fits f S := by
    rw [Nat.le_zero,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro emp x b hb
      by_contra hh
      exact emp (x,b) (Finset.mem_filter.mpr ⟨hb,hh⟩)
    · intro h x hx
      obtain ⟨s,b⟩ := Finset.mem_filter.mp hx
      exact b (h _ _ s)
  simp only [iff]

theorem relaxed_zero : Relaxed H k 0 ↔ KeyLaw H k := by
  simp only [Relaxed,Law.near_zero,KeyLaw]

theorem KeyLaw.relax (h : KeyLaw H k) (e : ℕ) : Relaxed H k e := by
  obtain ⟨q,hq⟩ := relaxed_zero.mpr h
  refine ⟨q,fun S hs => ?_⟩
  obtain ⟨T,sub,sz,lo⟩ := hq S hs
  refine ⟨T,sub,sz,lo.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply Finset.sum_le_sum
  intro f _
  split
  · rw [ite_eq_left (by omega)]
  split
  · exact (q T).nonneg f
  · exact le_rfl

#print axioms relaxed_zero
#print axioms KeyLaw.relax

end
end SampleCompression.SeedResearch.Rate
