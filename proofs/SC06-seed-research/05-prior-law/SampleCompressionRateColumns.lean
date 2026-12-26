import SampleCompressionRateMap

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! The dual column count on any domain. If a set of classifiers
is shattered by the evaluation columns, the classifiers can store
every binary word on logarithmically many inputs. -/
variable {X : Type} {H : Set (X → Bool)} {d : ℕ}

lemma dual_vc (hd : VCAtMost H d) :
    VCAtMost (Set.range (evalColumn H)) (2^(d+1)) := by
  intro A ha
  by_contra! big
  have cap : Fintype.card (Fin (d+1) → Bool) ≤ Fintype.card (↥A) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe]
      using big.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cap
  let row : (Fin (d+1) → Bool) → ↥H := fun b => (e b).val
  have ri : Function.Injective row := fun _ _ h => e.injective (Subtype.ext h)
  have column (i : Fin (d+1)) : ∃ x : X, ∀ b, (row b).val x = b i := by
    let f := Function.extend row (fun b => b i) (fun _ => false)
    obtain ⟨_,⟨x,rfl⟩,ok⟩ := ha f
    exact ⟨x,fun b => (ok (row b) (e b).property).trans (ri.extend_apply _ _ b)⟩
  choose x hx using column
  have xi : Function.Injective x := by
    intro i j hij
    let b := fun l => decide (l = i)
    have eq : b i = b j := (hx i b).symm.trans
      ((congrArg (row b).val hij).trans (hx j b))
    by_contra h
    simp [b,Ne.symm h] at eq
  have sh : Shatters H (Finset.univ.image x) := by
    intro g
    refine ⟨(row (g ∘ x)).val,(row _).property,?_⟩
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hx i _
  have le := hd _ sh
  rw [Finset.card_image_of_injective _ xi,Finset.card_univ,Fintype.card_fin] at le
  omega

theorem column_count [Fintype H] [Fintype (ColumnDomain H)] {b : ℕ}
    (hd : VCAtMost H d) (hh : Fintype.card H ≤ 2^(2^b : ℕ)) :
    Fintype.card (ColumnDomain H) ≤ 2^(2^(b+d+3) : ℕ) := by
  let G := (Set.range (evalColumn H)).toFinset
  have eq : (↑G : Set (↥H → Bool)) = Set.range (evalColumn H) := Set.coe_toFinset _
  have hdual : VCAtMost (↑G : Set (↥H → Bool)) (2^(d+1)) := by rw [eq]; exact dual_vc hd
  have num : Fintype.card H ≤ 2^(d+1)*2^(2^b : ℕ) :=
    hh.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have step := Exchange.trace_bound hdual num
  have card : G.card = Fintype.card (ColumnDomain H) := by
    exact Set.toFinset_card _
  rw [← card]
  refine step.trans (Nat.pow_le_pow_right (by decide) ?_)
  have e : 2^(b+d+3) = 2^b * 4 * 2^(d+1) := by ring
  rw [e]
  exact Nat.mul_le_mul_right _ (by have : 1 ≤ 2^b := Nat.one_le_two_pow; omega)

#print axioms dual_vc
#print axioms column_count

end
end SampleCompression.SeedResearch.Rate
