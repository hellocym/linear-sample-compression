import SampleCompressionExactTailTests

/-! A genuine prior-tail improvement over exact-fit shared priors. -/
namespace SampleCompression.SeedResearch
open scoped BigOperators

def eightHot (i : Fin 8) : Fin 8→Bool := fun x => decide (x=i)

def EightHotClass : Set (Fin 8→Bool) :=
  {g | g=(fun _ => false) ∨ ∃ i : Fin 8,g=eightHot i}

noncomputable def eightHotPool : Finset (Fin 8→Bool) :=
  by classical exact Finset.univ.image eightHot

lemma eightHot_injective : Function.Injective eightHot := by
  intro i j h
  have he := congrFun h i
  simpa [eightHot] using he

lemma eightHotPool_card : eightHotPool.card=8 := by
  classical
  unfold eightHotPool
  rw [Finset.card_image_of_injective _ eightHot_injective,Finset.card_univ,Fintype.card_fin]

lemma eightHot_mem_pool (i : Fin 8) : eightHot i∈eightHotPool := by
  classical
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- On the all-negative sample, one-hot error masses add to one. -/
theorem eight_hot_error_sum (S : Sample (Fin 8)) (w : Fin 8×Bool→ℝ)
    (hfit : Fits (fun _=>false) S) (hw1 : ∑ z∈S,w z=1) :
    (∑ i : Fin 8,weightedErr S w (eightHot i))=1 := by
  classical
  unfold weightedErr
  rw [Finset.sum_comm,← hw1]
  apply Finset.sum_congr rfl
  intro z hz
  have hfalse : z.2=false := (hfit z.1 z.2 hz).symm
  simp [eightHot,hfalse]

theorem eight_hot_has_cheap_row (S : Sample (Fin 8)) (w : Fin 8×Bool→ℝ)
    (hS : Realizable EightHotClass S) (hw1 : ∑ z∈S,w z=1) :
    ∃ i : Fin 8,weightedErr S w (eightHot i)≤1/8 := by
  classical
  obtain ⟨g,hg,hfit⟩ := hS
  rcases hg with rfl | ⟨i,rfl⟩
  · by_contra! hn
    have hlt : (∑ _i : Fin 8,(1/8:ℝ))<∑ i : Fin 8,weightedErr S w (eightHot i) :=
      Finset.sum_lt_sum_of_nonempty (by simp) (fun i _ => hn i)
    rw [eight_hot_error_sum S w hfit hw1] at hlt
    norm_num at hlt
  · refine ⟨i,?_⟩
    have hz : weightedErr S w (eightHot i)=0 := by
      unfold weightedErr
      apply Finset.sum_eq_zero
      intro z hz
      simp [hfit z.1 z.2 hz]
    rw [hz]
    norm_num

/-- A common zero-seed proper prior has radius three for every realizable
partial sample, even though uniform exact-fit mass 1/8 is impossible. -/
theorem eight_hot_seedless_tail : TailSeedPool EightHotClass 0 3 := by
  classical
  let p : (Fin 8→Bool)→ℝ := fun _ => 1/8
  refine ⟨fun _ => eightHotPool,fun _ => p,?_⟩
  intro S hS
  refine ⟨∅,Finset.empty_subset _,by simp,?_,?_⟩
  · constructor
    · intro g _
      norm_num [p]
    · simp [p,eightHotPool_card]
  · intro w _ hw1
    obtain ⟨i,hi⟩ := eight_hot_has_cheap_row S w hS hw1
    have hm : eightHot i∈eightHotPool.filter (fun g=>weightedErr S w g≤1/8) :=
      Finset.mem_filter.mpr ⟨eightHot_mem_pool i,hi⟩
    have hmass : p (eightHot i)≤∑ g∈eightHotPool.filter (fun g=>weightedErr S w g≤1/8),p g :=
      Finset.single_le_sum (fun g (_ : g∈eightHotPool.filter (fun g=>weightedErr S w g≤1/8)) => by norm_num [p]) hm
    change (1/8:ℝ)≤_ at hmass
    change 1≤(2:ℝ)^3*(∑ g∈eightHotPool.filter (fun g=>weightedErr S w g≤1/8),p g)
    norm_num only [show (2:ℝ)^3=8 by norm_num]
    linarith

/-- Any normalized vector over the nine distinct full rows cannot
give all of them exact-fit mass at least one eighth. -/
theorem eight_hot_exact_fit_capacity (p : Fin 9→ℝ) (hn : ∑ i,p i=1) :
    ¬ ∀ i,(1/8:ℝ)≤p i := by
  intro h
  have he : (∑ _i : Fin 9,(1/8:ℝ))≤∑ i,p i :=
    Finset.sum_le_sum fun i _ => h i
  rw [hn] at he
  norm_num at he

#print axioms eight_hot_error_sum
#print axioms eight_hot_seedless_tail
#print axioms eight_hot_exact_fit_capacity

end SampleCompression.SeedResearch
