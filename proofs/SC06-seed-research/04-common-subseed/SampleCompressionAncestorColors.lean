import SampleCompressionMassObstruction

/-! A finite palette with a choice of common successor for every set of
at most s colors. Ancestor sets rule out short directed closed walks. -/
namespace SampleCompression.SeedResearch.Ancestor
open scoped Classical
noncomputable section

abbrev NameTag (s : ℕ) := Fin (s*(s+1)^s+1)

abbrev Color (s : ℕ) := {v : NameTag s × (Fin (s+1) → Finset (NameTag s)) //
    ∀ i, v.1 ∈ v.2 i ∧ (v.2 i).card ≤ (s+1)^i.val}

abbrev Point (s : ℕ) := {B : Finset (Color s) // B.card ≤ s}

variable {s : ℕ}

def tag (v : Color s) := v.val.1

def layer (v : Color s) (j : ℕ) : Finset (NameTag s) :=
  v.val.2 ⟨min j s, by omega⟩

lemma own (v : Color s) (j : ℕ) : tag v ∈ layer v j :=
  (v.property _).1

lemma size_layer (v : Color s) (j : ℕ) : (layer v j).card ≤ (s+1)^j :=
  (v.property ⟨min j s, by omega⟩).2.trans
    (Nat.pow_le_pow_right (by omega) (min_le_left j s))

def past (B : Point s) (j : ℕ) := B.val.biUnion fun v => layer v j

lemma past_size (B : Point s) (j : ℕ) : (past B j).card ≤ s*(s+1)^j := by
  calc
    _ ≤ ∑ v ∈ B.val, (layer v j).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ B.val, (s+1)^j := Finset.sum_le_sum fun v _ => size_layer v j
    _ = B.val.card * (s+1)^j := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ B.property

lemma fresh (B : Point s) : ∃ a : NameTag s, a ∉ past B s := by
  by_contra! h
  have hu := Finset.card_le_card (show Finset.univ ⊆ past B s from fun a _ => h a)
  rw [Finset.card_univ,Fintype.card_fin] at hu
  exact Nat.not_succ_le_self _ (hu.trans (past_size B s))

def name (B : Point s) : NameTag s := (fresh B).choose

def grow (B : Point s) : ℕ → Finset (NameTag s)
  | 0 => {name B}
  | j+1 => insert (name B) (past B j)

lemma grow_fits (B : Point s) (j : ℕ) :
    name B ∈ grow B j ∧ (grow B j).card ≤ (s+1)^j := by
  cases j with
  | zero => simp [grow]
  | succ j =>
    refine ⟨by simp [grow],?_⟩
    rw [grow]
    calc
      _ ≤ (past B j).card + 1 := Finset.card_insert_le _ _
      _ ≤ s*(s+1)^j + (s+1)^j := Nat.add_le_add (past_size B j) (Nat.one_le_pow j _ (by omega))
      _ = _ := by rw [pow_succ]; ring

def nextColor (B : Point s) : Color s :=
  ⟨(name B,fun i => grow B i.val), fun i => grow_fits B i.val⟩

lemma avoids {B : Point s} {v : Color s} (h : v ∈ B.val) :
    tag (nextColor B) ∉ layer v s :=
  fun hh => (fresh B).choose_spec (Finset.mem_biUnion.mpr ⟨v,h,hh⟩)

lemma inherit_layer {B : Point s} {v : Color s} (h : v ∈ B.val)
    (j : ℕ) (hj : j < s) : layer v j ⊆ layer (nextColor B) (j+1) := by
  intro a ha
  change a ∈ grow B (min (j+1) s)
  rw [min_eq_left hj,grow]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v,h,ha⟩)

#print axioms avoids
#print axioms inherit_layer

end
end SampleCompression.SeedResearch.Ancestor
