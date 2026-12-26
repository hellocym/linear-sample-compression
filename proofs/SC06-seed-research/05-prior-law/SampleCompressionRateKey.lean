import SampleCompressionRateLocal

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Extract one key from a discounted cover. All success tests below
refer to the entire sample, not just the remainder outside the key. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {k r : ℕ}

/-- One table for every sample length. No label or sample length is
given to the decoder except for the displayed key. -/
def KeyLaw (H : Set (X → Bool)) (k : ℕ) :=
  ∃ q : Sample X → Law X, ∀ S, Realizable H S →
    ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧
      (((S.card / k : ℕ) : ℝ)+2)^k * (q T).hit S ≥ 1

lemma good_key (q : Sample X → Law X) {S : Sample X} {u : ℝ}
    (hu : 16 ≤ u) (hm : (S.card:ℝ) ≤ 2*u*k) (hk : 4*r+1 ≤ k)
    (h : discount u^r ≤ ∑ T ∈ S.powerset, discount u^T.card * (q T).hit S) :
    ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧
      discount u^r / 2 ≤ 4^k * (q T).hit S := by
  let F := S.powerset.filter (fun T => T.card ≤ k)
  have ne : F.Nonempty := ⟨∅,by simp [F]⟩
  obtain ⟨U,hU,best⟩ := Finset.exists_max_image F (fun T => (q T).hit S) ne
  obtain ⟨sub,cd⟩ := Finset.mem_filter.mp hU
  refine ⟨U,Finset.mem_powerset.mp sub,cd,?_⟩
  have hp : 0 < u := by linarith
  have hδ : discount u ≤ (2*u)⁻¹ := by
    unfold discount
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
  calc
    _ ≤ ∑ T ∈ F, discount u^T.card*(q T).hit S :=
      short_mass hu hm hk _ (fun _ => Law.hit_le _ _) h
    _ ≤ ∑ T ∈ F, ((2*u)⁻¹)^T.card*(q U).hit S := by
      refine Finset.sum_le_sum fun T hT => mul_le_mul
        (pow_le_pow_left₀ (disc_nonneg _) hδ _) (best T hT) (Law.hit_pos _ _) (by positivity)
    _ ≤ ∑ T ∈ S.powerset, ((2*u)⁻¹)^T.card*(q U).hit S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg (by positivity) (Law.hit_pos _ _))
    _ ≤ _ := by
      rw [← Finset.sum_mul,pow_sum]
      exact mul_le_mul_of_nonneg_right (growth hu hm) (Law.hit_pos _ _)

def pool (q : ℕ → Sample X → Law X) (T : Sample X) : Law X :=
  blend (Finset.range (Fintype.card (X × Bool)+1)) share share_pos (share_le _)
    (fun i => q i T) (q 0 T)

lemma pool_le (q : ℕ → Sample X → Law X) (T S : Sample X) {i : ℕ} (hi : i ≤ S.card) :
    (((i:ℝ)+2)^2)⁻¹ * (q i T).hit S ≤ (pool q T).hit S := by
  have mem : i ∈ Finset.range (Fintype.card (X × Bool)+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans (Finset.card_le_univ S)))
  unfold pool
  apply le_trans (mul_le_mul_of_nonneg_right (share_lo i) (Law.hit_pos _ _))
  apply le_trans _ (blend_hit _ _ _ _ _ _ _)
  exact Finset.single_le_sum (f := fun j => share j*(q j T).hit S)
    (fun j _ => mul_nonneg (share_pos j) (Law.hit_pos _ _)) mem

#print axioms good_key

end
end SampleCompression.SeedResearch.Rate
