import SampleCompressionSideInformation
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Image

/-! SC05 partial unconditional bit elimination and the finite Hall reduction. -/
namespace SampleCompression.SideInformation
universe u
variable {X : Type u}

theorem zero_points_bits {H : Set (X → Bool)} {b : ℕ}
    (h : SideCompressible H 0 b) : Compressible H b := by
  classical
  obtain ⟨e,d,hd⟩ := h
  let g : Fin (2^b) → X → Bool := fun i => d (∅,i)
  let C : Finset (X → Bool) := Finset.univ.image g
  have hC : C.card ≤ 2^b := by
    calc
      C.card ≤ (Finset.univ : Finset (Fin (2^b))).card := Finset.card_image_le
      _ = 2^b := by simp
  obtain ⟨enc,dec,hok⟩ := Combinatorial.compressible_of_card_le_pow C hC
  refine ⟨enc,dec,?_⟩
  intro S hs
  obtain ⟨_,hcard,hfit⟩ := hd S hs
  have h0 : (e S).1 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  apply hok S
  refine ⟨g (e S).2,?_ ,?_⟩
  · simp [C]
  · have he : (∅,(e S).2) = e S := by rw [←h0]
    simpa [g,he] using hfit

/-- Equal lower and upper degree thresholds imply Hall's condition.
This is the exact finite double-counting step of the pattern matching argument. -/
theorem degree_hall {P W : Type*} [Fintype P] [Fintype W] (R : P → W → Prop)
    [∀ p w, Decidable (R p w)] (D : ℕ) (hD : 0 < D)
    (hp : ∀ p, D ≤ ((Finset.univ : Finset W).filter (R p)).card)
    (hw : ∀ w, ((Finset.univ : Finset P).filter (fun p => R p w)).card ≤ D) :
    ∃ f : P → W, Function.Injective f ∧ ∀ p, R p (f p) := by
  classical
  let t (p : P) : Finset W := Finset.univ.filter (R p)
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp (by
    intro s
    let V := s.biUnion t
    have hm : ∀ p ∈ s, D ≤ (V.bipartiteAbove R p).card := by
      intro p hps
      have hh : t p ⊆ V.bipartiteAbove R p := by
        intro w hw'
        have hr := (Finset.mem_filter.mp hw').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hps,hw'⟩,hr⟩
      exact (hp p).trans (Finset.card_le_card hh)
    have hn : ∀ w ∈ V, (s.bipartiteBelow R w).card ≤ D := by
      intro w _
      apply le_trans (Finset.card_le_card ?_) (hw w)
      intro p hp'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp').2⟩
    have hcount : s.card * D ≤ V.card * D := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_card_nsmul R hm hn
    exact Nat.le_of_mul_le_mul_right hcount hD)
  exact ⟨f,hf,fun p => (Finset.mem_filter.mp (hmem p)).2⟩

/-- Numeric estimate in the reserved-length matching of Proposition 11. -/
theorem matching_weight (M k b : ℕ) (h : 3 * (3*k+b) ≤ 2*M) :
    2^b * 5^M ≤ 8^(M-k) := by
  have hk : k ≤ M := by omega
  have h2 : 2^(3*(3*k+b)) ≤ 2^(2*M) :=
    Nat.pow_le_pow_right (by decide) h
  have hc : (5^M * 2^(3*k+b))^3 ≤ (8^M)^3 := by
    calc
      _ = 5^(3*M) * 2^(3*(3*k+b)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        congr 2 <;> omega
      _ ≤ 5^(3*M) * 2^(2*M) := Nat.mul_le_mul_left _ h2
      _ = 500^M := by
        rw [pow_mul, pow_mul, ← mul_pow]
        norm_num
      _ ≤ 512^M := Nat.pow_le_pow_left (by decide) _
      _ = (8^M)^3 := by rw [← pow_mul, mul_comm M 3, pow_mul]; norm_num
  have hh : 5^M * 2^(3*k+b) ≤ 8^M := by
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hc
  have he : (2^b * 5^M) * 8^k = 5^M * 2^(3*k+b) := by
    rw [pow_add]
    have h8 : 8^k = 2^(3*k) := by rw [pow_mul]; norm_num
    rw [h8]
    ac_rfl
  have hM : 8^(M-k) * 8^k = 8^M := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hmul : (2^b * 5^M) * 8^k ≤ 8^(M-k) * 8^k := by rw [he,hM]; exact hh
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))

#print axioms matching_weight
#print axioms zero_points_bits
#print axioms degree_hall
end SampleCompression.SideInformation
