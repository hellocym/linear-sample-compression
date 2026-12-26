import SampleCompressionRateColumns

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! The number of hypotheses in place of the number of inputs.
No finiteness or topology on the input domain is required here. -/
variable {X : Type} {H : Set (X → Bool)} {n r a b d : ℕ}

theorem row_bound [Fintype H] (hn : 0 < n) (hc : Compressible (Copies H n) a)
    (small : a ≤ r*n) (hd : VCAtMost H d) (hh : Fintype.card H ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(6*r+(b+d+3)+10)) := by
  let _ : Fintype (ColumnDomain H) := Fintype.ofFinite _
  exact column_bound hn hc small (column_count hd hh)

lemma indexed_shatter {A : Finset X} (h : Shatters H A) (g : ↥A → Bool) :
    ∃ f ∈ H, ∀ x : ↥A, f x.val = g x := by
  have hi : Function.Injective (Subtype.val : ↥A → X) := Subtype.val_injective
  obtain ⟨f,hf,fit⟩ := h (Function.extend Subtype.val g (fun _ => false))
  exact ⟨f,hf,fun x => (fit x.val x.property).trans (hi.extend_apply _ _ _)⟩

theorem power_vc (hn : 0 < n) (hc : Compressible (Copies H n) a)
    (small : a ≤ r*n) : VCAtMost H (6*r) := by
  intro A sh
  let e : Fin (n*A.card) ≃ Fin n × ↥A :=
    Fintype.equivOfCardEq (by simp)
  let proj := fun i => ((e i).1,(e i).2.val)
  have cube : Compressible (Set.univ : Set (Fin (n*A.card) → Bool)) a := by
    apply pull hc proj
    intro g _
    have ok (i : Fin n) := indexed_shatter sh (fun x => g (e.symm (i,x)))
    choose f hf he using ok
    refine ⟨fun p => f p.1 p.2,hf,?_⟩
    funext i
    exact (congrArg g (e.symm_apply_apply i)).symm.trans (he _ _).symm
  apply le_of_mul_le_mul_left _ hn
  exact (full_cube_linear_lower cube).trans
    ((Nat.mul_le_mul_left 6 small).trans_eq (by ring))

theorem row_size [Fintype H] (hn : 0 < n) (hc : Compressible (Copies H n) a)
    (small : a ≤ r*n) (hh : Fintype.card H ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(12*r+b+13)) := by
  rw [show 12*r+b+13 = 6*r+(b+6*r+3)+10 by omega]
  exact row_bound hn hc small (power_vc hn hc small) hh

#print axioms row_bound
#print axioms power_vc
#print axioms row_size

end
end SampleCompression.SeedResearch.Rate
