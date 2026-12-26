import SampleCompressionBlockTriangle
import SampleCompressionBlockForcing

/-! Every total class covering the block samples has VC dimension at
least the maximum induced domination number once the blocks are long
enough. Only rows with one positive slot per block are needed. -/
namespace SampleCompression.SeedResearch.HiddenBlock
open scoped Classical
variable {I : Type} [Fintype I] {s d : ℕ}

def unitRow (v : I → Fin s) : Row I s :=
  fun i a => decide (a = v i)

variable (R : I → I → Prop)

def ExtendsUnits (H : Set (Point I s → Bool)) : Prop :=
  ∀ v : I → Fin s, Realizable H (sample R (unitRow v))

noncomputable def probe (i : I) (v : I → Fin s) :=
  input R (unitRow v) (i,v i)

omit [Fintype I] in
lemma probe_eq (i : I) {u v : I → Fin s} (h : u i = v i)
    (he : ∀ j, j ≠ i → R i j → u j = v j) : probe R i u = probe R i v := by
  unfold probe
  rw [h]
  refine Prod.ext rfl ?_
  funext j a
  simp only [input,visible,unitRow]
  by_cases e : i = j
  · subst j
    rw [h]
  simp only [ite_eq_right e]
  by_cases hR : R i j
  · rw [he j (Ne.symm e) hR]
  simp only [ite_eq_right hR]

omit [Fintype I] in
lemma probe_slot (i : I) {v : I → Fin s} (a : Fin s) (hle : a ≤ v i)
    (u : I → Fin s) (hi : u i = a) (he : ∀ j, j ≠ i → u j = v j) :
    probe R i u = input R (unitRow v) (i,a) := by
  unfold probe
  rw [hi]
  refine Prod.ext rfl ?_
  funext j b
  simp only [input,visible,unitRow]
  by_cases e : i = j
  · subst j
    simp only [hi,ite_true]
    split
    · rename_i hb
      simp only [decide_eq_false hb.ne,decide_eq_false (lt_of_lt_of_le hb hle).ne]
    rfl
  rw [he j (Ne.symm e)]

noncomputable def mask (a b : I → Fin s) (C : Finset I) (j : I) :=
  if j ∈ C then a j else b j

omit [Fintype I] in
lemma probe_quiet (i j : I) (hne : j ≠ i) (hr : ¬ R i j)
    (a b : I → Fin s) (S : Finset I) :
    probe R i (mask a b (insert j S)) = probe R i (mask a b S) := by
  apply probe_eq
  · simp [mask,Ne.symm hne]
  intro l _ hl
  have h : l ≠ j := by rintro rfl; exact hr hl
  simp [mask,h]

lemma probe_change (a b : I → Fin s) (h : ∀ i, a i < b i)
    {g : Point I s → Bool} (hg : Fits g (sample R (unitRow b))) (i : I) :
    g (probe R i (mask a b ∅)) ≠ g (probe R i (mask a b {i})) := by
  have h1 := probe_slot R i (b i) le_rfl (mask a b ∅) (by simp [mask])
    (fun j _ => by simp [mask])
  have h2 := probe_slot R i (a i) (h i).le (mask a b {i}) (by simp [mask])
    (fun j hj => by simp [mask,hj])
  have hv (c : Fin s) : g (input R (unitRow b) (i,c)) = decide (c = b i) :=
    hg _ _ (Finset.mem_image.mpr ⟨(i,c),Finset.mem_univ _,rfl⟩)
  rw [h1,h2,hv,hv]
  simp [ne_of_lt (h i)]

noncomputable def chooseEdge (C D : Finset I) (i : I) : Fin 3 :=
  if i ∈ D then if i ∈ C then 1 else 2 else 0

def high (t : I → Triple) (p : I → Fin 3) (i : I) := (edge (t i) (p i)).2

noncomputable def coordinate (t : I → Triple) (p : I → Fin 3) (S : Finset I) (i : I) :=
  if i ∈ S then (edge (t i) (p i)).1 else (edge (t i) (p i)).2

omit [Fintype I] in
lemma edge_data (t : I → Triple) (C D : Finset I) (i : I) :
    coordinate t (chooseEdge C D) (C ∪ D) i = (if i ∈ C then (t i).a else (t i).b) ∧
    high t (chooseEdge C D) i = (if i ∈ D then (t i).c else (t i).b) := by
  by_cases hc : i ∈ C <;> by_cases hd : i ∈ D <;>
    simp [coordinate,high,chooseEdge,edge,hc,hd]

/-- The threshold is uniform over the graph, the completion, and d. -/
theorem completion_budget (I : Type) [Fintype I] :
    ∃ N : ℕ, ∀ {s d : ℕ}, N ≤ s → ∀ (R : I → I → Prop) (H : Set (Point I s → Bool)),
      ExtendsUnits R H → VCAtMost H d → Budget R d := by
  obtain ⟨n,hn⟩ := product_triangle I (Finset I → I → Bool)
  refine ⟨n+1,?_⟩
  intro s d hs R H he hd
  unfold ExtendsUnits Realizable at he
  choose g hg fit using he
  let cut (x : ℕ) : Fin s := if h : x < s then ⟨x,h⟩ else ⟨0,by omega⟩
  let color (e : I → ℕ × ℕ) (S : Finset I) (i : I) :=
    g (fun j => cut (e j).2) (probe R i (fun j => cut (if j ∈ S then (e j).1 else (e j).2)))
  obtain ⟨t,ht,eq⟩ := hn color
  let a (i) := cut (t i).a
  let b (i) := cut (t i).b
  let c (i) := cut (t i).c
  have hab (i) : a i < b i := by
    have h1 := (t i).ab
    have h2 := (t i).bc
    have h3 := ht i
    simp only [a,b,cut,dite_eq_left (show (t i).a < s by omega),
      dite_eq_left (show (t i).b < s by omega)]
    exact h1
  let p (i) (C) := probe R i (mask a b C)
  let F (i) (C) := g b (p i C)
  have quiet (i j) (hne : j ≠ i) (hr : ¬ R i j) (S) : F i (insert j S) = F i S :=
    congrArg (g b) (probe_quiet R i j hne hr a b S)
  refine matrix_budget R F hd (probe_change R a b hab (fit b)) quiet p
    (fun x => x.1.1) (fun _ _ => rfl) ?_
  intro D
  refine ⟨g (mask c b D),hg _,fun i C => ?_⟩
  let z : I → Fin 3 := fun _ => 0
  have h1 : (fun j => cut (high t (chooseEdge C D) j)) = mask c b D := by
    funext j
    rw [(edge_data t C D j).2]
    by_cases hj : j ∈ D <;> simp [mask,c,b,hj]
  have h2 : (fun j => cut (coordinate t (chooseEdge C D) (C ∪ D) j)) = mask a b C := by
    funext j
    rw [(edge_data t C D j).1]
    by_cases hj : j ∈ C <;> simp [mask,a,b,hj]
  have h3 : (fun j => cut (coordinate t z (C ∪ D) j)) = mask a b (C ∪ D) := by
    funext j
    simp only [coordinate,edge,z,ite_true]
    by_cases hj : j ∈ C ∪ D <;> simp only [mask,ite_true,ite_false,hj,a,b]
  have hh := congrFun (congrFun (eq (chooseEdge C D) z) (C ∪ D)) i
  change g (fun j => cut (high t (chooseEdge C D) j))
    (probe R i (fun j => cut (coordinate t (chooseEdge C D) (C ∪ D) j))) =
      g b (probe R i (fun j => cut (coordinate t z (C ∪ D) j))) at hh
  rw [h1,h2,h3] at hh
  exact hh

#print axioms completion_budget

/-- The decoder works for all partial block samples, even when the
total class was only assumed to realize the one-hot rows. -/
theorem partial_from_extension (I : Type) [Fintype I] :
    ∃ N : ℕ, ∀ {s d : ℕ}, N ≤ s → ∀ (R : I → I → Prop) (H : Set (Point I s → Bool)),
      ExtendsUnits R H → VCAtMost H d → Scheme (partials (s := s) R) d 1 := by
  obtain ⟨N,hN⟩ := completion_budget I
  exact ⟨N,fun hs R H he hd => upper R (hN hs R H he hd) (by decide)⟩

/-- The explicit partial-VC-one examples cannot have low-VC extensions,
even if only their one-hot rows have to be extended. -/
theorem no_low_completion (k : ℕ) :
    ∃ N : ℕ, ∀ s ≥ N, PartialVCOne (partials (s := s) (graph (k := k))) ∧
      ∀ H : Set (Point (V k) s → Bool), ExtendsUnits graph H → ¬ VCAtMost H k := by
  obtain ⟨N,hN⟩ := completion_budget (V k)
  exact ⟨N,fun _ hs => ⟨low graph (fun i j _ => complete i j),
    fun H he hd => hard k (hN hs graph H he hd)⟩⟩

#print axioms partial_from_extension
#print axioms no_low_completion

end SampleCompression.SeedResearch.HiddenBlock
