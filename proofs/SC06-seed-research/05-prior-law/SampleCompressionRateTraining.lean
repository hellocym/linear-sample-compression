import SampleCompressionRateTest

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Train on a smaller sample while controlling the total mass of
all predictions that are accurate on the training data but bad under
a prescribed weighting of the full sample. -/
variable {X : Type} [Fintype X] {z : ℝ}

abbrev Kernel (X : Type) := Sample X → (X → Bool) → ℝ

def survives (q : Kernel X) (T R : Sample X) : ℝ :=
  ∑ f, if Fits f R then q T f else 0

def loadSum (q : Kernel X) (z : ℝ) (R : Sample X) : ℝ :=
  ∑ T ∈ R.powerset, z^T.card * survives q T R

lemma survives_nonneg (q : Kernel X) (hn : ∀ T f, 0 ≤ q T f) (T R : Sample X) :
    0 ≤ survives q T R := by
  apply Finset.sum_nonneg
  intro f _
  split
  · exact hn T f
  · exact le_rfl

lemma train_insert (q : Kernel X) (hn : ∀ T f, 0 ≤ q T f) (hz : 0 ≤ z)
    (R : Sample X) (x : X × Bool) :
    loadSum q z (insert x R) ≤
    ∑ T ∈ R.powerset, z^T.card *
      (survives q T (insert x R) + z * survives q (insert x T) R) := by
  simp_rw [mul_add,Finset.sum_add_distrib]
  by_cases hx : x ∈ R
  · rw [Finset.insert_eq_of_mem hx]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun T _ =>
      mul_nonneg (by positivity) (mul_nonneg hz (survives_nonneg q hn _ _)))
  have miss (T : Sample X) (ht : T ∈ R.powerset) : x ∉ T :=
    fun h => hx (Finset.mem_powerset.mp ht h)
  have dis : Disjoint R.powerset (R.powerset.image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro U hu h
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp h
    exact miss _ hu (Finset.mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (R.powerset : Set (Sample X)) := by
    intro A ha B hb eq
    have t := congrArg (fun U : Sample X => U.erase x) eq
    simpa [Finset.erase_insert (miss A ha),Finset.erase_insert (miss B hb)] using t
  unfold loadSum
  rw [Finset.powerset_insert,Finset.sum_union dis,Finset.sum_image inj]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun T ht => ?_
  rw [Finset.card_insert_of_notMem (miss T ht),pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hz
  apply Finset.sum_le_sum
  intro f _
  split
  · rename_i h
    rw [ite_eq_left (show Fits f R from fun u v hv => h u v (Finset.mem_insert_of_mem hv))]
  split
  · exact hn _ _
  · exact le_rfl

#print axioms train_insert

end
end SampleCompression.SeedResearch.Rate
