import SampleCompressionRateThreshold

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Try a uniformly random submessage, then overwrite the entire
received message. The encoder need not know which prediction is used. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {S T U : Sample X}

omit [Fintype X] in
lemma patch_errors (hs : Realizable H S) (sub : U ⊆ S)
    (f : X → Bool) (he : errors f S ⊆ U) : Fits (patch (fun _ => f) U) S := by
  obtain ⟨g,_,hg⟩ := hs
  intro x y hy
  have agree (c : Bool) (hc : (x,c) ∈ U) : c = y :=
    (hg _ _ (sub hc)).symm.trans (hg _ _ hy)
  unfold patch
  split
  · exact agree _ (by assumption)
  split
  · exact agree _ (by assumption)
  by_contra h
  have hit : (x,y) ∈ U := he (Finset.mem_filter.mpr ⟨hy,h⟩)
  cases y <;> contradiction

def correct (U : Sample X) (q : Law X) :=
  blend Finset.univ q.prob q.nonneg q.total.le
    (fun f => point (patch (fun _ => f) U)) q

def corrected (q : Sample X → Law X) (U : Sample X) :=
  pad (fun T => correct U (q T)) U

lemma correct_hit (q : Law X) (hs : Realizable H S) (sub : U ⊆ S)
    (T : Sample X) :
    (∑ f, if T ∪ errors f S ⊆ U then q.prob f else 0) ≤ (correct U q).hit S := by
  unfold correct
  apply le_trans _ (blend_hit _ _ _ _ _ _ _)
  apply Finset.sum_le_sum
  intro f _
  split
  · rename_i h
    let g := patch (fun _ => f) U
    have ok : Fits g S := patch_errors hs sub f (Finset.subset_union_right.trans h)
    have eq : (point g).hit S = 1 := by
      unfold Law.hit
      rw [Finset.sum_eq_single g]
      · simp [point,ok]
      · intro a _ ha
        simp [point,ha]
      · simp
    change q.prob f ≤ q.prob f * (point g).hit S
    rw [eq,mul_one]
  · exact mul_nonneg (q.nonneg _) (Law.hit_pos _ _)

lemma corrected_hit (q : Sample X → Law X) (hs : Realizable H S) (sub : U ⊆ S)
    (T : Sample X) :
    ((2:ℝ)^U.card)⁻¹ * (∑ f, if T ∪ errors f S ⊆ U then (q T).prob f else 0) ≤
      (corrected q U).hit S := by
  unfold corrected
  apply le_trans _ (pad_hit _ _ _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases h : T ⊆ U
  · exact (correct_hit (q T) hs sub T).trans (Finset.single_le_sum
      (f := fun V => (correct U (q V)).hit S) (fun _ _ => Law.hit_pos _ _)
      (Finset.mem_powerset.mpr h))
  have no (f : X → Bool) : ¬ T ∪ errors f S ⊆ U :=
    fun hh => h (Finset.subset_union_left.trans hh)
  simp only [no,ite_false,Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ => Law.hit_pos _ _

#print axioms patch_errors
#print axioms corrected_hit

end
end SampleCompression.SeedResearch.Rate
