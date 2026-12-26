import SampleCompressionExchangeTransfer

/-! Whatever first query is made, a label can be chosen so that
after any second query some branch has at most three local rows. -/
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

def pool (p q : Key (Fin 4)) (a b : Bool) : Finset (Row (Fin 4)) :=
  Finset.univ.filter fun r => bit r p = a ∧ bit r q = b

def near (p q : Key (Fin 4)) (r : Row (Fin 4)) : Bool :=
  match r.1 with
  | none => true
  | some (i,_) => decide (i = p.1 ∨ i = q.1)

set_option maxHeartbeats 1600000 in
theorem table :
    ∀ p : Port, ∃ a : Bool, ∀ (i : Fin 2) (q : Port), ∃ b : Bool,
      (pool (0,p) (i.castLE (by decide),q) a b).card ≤ 3 ∧
      ∀ r : Row (Fin 4), r ∈ pool (0,p) (i.castLE (by decide),q) a b →
        near (0,p) (i.castLE (by decide),q) r = true := by
  decide +kernel

#print axioms table


variable [DecidableEq I]

def restore (i j : I) (r : Row (Fin 4)) : Row I :=
  (r.1.map fun p => (if p.1 = 0 then i else j,p.2),r.2)

omit [DecidableEq I] in
lemma restored (i j : I) (f : I → Fin 4) (fi : f i = 0)
    (hi : ∀ a, f a = f i ↔ a = i) (hj : ∀ a, f a = f j ↔ a = j)
    (r : Row I) (p q : Port)
    (h : near (0,p) (f j,q) (shrinkRow f r) = true) :
    restore i j (shrinkRow f r) = r := by
  rcases r with ⟨_|⟨x,b⟩,c⟩
  · rfl
  simp only [near,shrinkRow,Option.map_some,decide_eq_true_eq] at h
  rw [← fi,hi,hj] at h
  rcases h with rfl | rfl
  · simp [restore,shrinkRow,fi]
  by_cases he : f x = 0
  · have eq : x = i := (hi _).mp (he.trans fi.symm)
    simp [restore,shrinkRow,eq,fi]
  simp [restore,shrinkRow,he]

lemma small_side (p : Key I) : ∃ a : Bool, ∀ q : Key I, ∃ b : Bool, ∃ D : Finset (Row I),
    D.card ≤ 3 ∧ ∀ r : Row I, bit r p = a → bit r q = b → r ∈ D := by
  obtain ⟨i,p⟩ := p
  obtain ⟨a,win⟩ := table p
  refine ⟨a,?_⟩
  rintro ⟨j,q⟩
  let f (x : I) : Fin 4 := if x = i then 0 else if x = j then 1 else 2
  have fi : f i = 0 := by simp [f]
  have hi (x) : f x = f i ↔ x = i := by
    by_cases he : x = i
    · simp [he]
    simp [f,he]; split_ifs <;> decide
  have hj (x) : f x = f j ↔ x = j := by
    by_cases eq : j = i
    · subst j; exact hi _
    by_cases he : x = j
    · simp [he]
    simp [f,eq,he]; split_ifs <;> decide
  let j' : Fin 2 := ⟨(f j).val,by simp [f]; split_ifs <;> decide⟩
  obtain ⟨b,lim,ok⟩ := win j' q
  let D := pool (0,p) (f j,q) a b
  refine ⟨b,D.image (restore i j),Finset.card_image_le.trans lim,?_⟩
  intro r ha hb
  have mem : shrinkRow f r ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · rw [← fi,shrink_bit _ hi]; exact ha
    rw [shrink_bit _ hj]; exact hb
  exact Finset.mem_image.mpr ⟨_,mem,restored i j f fi hi hj r p q (ok _ mem)⟩

theorem top_peels : PositivePeels (top I) 4 := by
  intro Z ne
  obtain ⟨x,hx⟩ := ne
  refine ⟨x,hx,?_⟩
  rintro ⟨p,_,move⟩
  obtain ⟨a,ha⟩ := small_side p
  obtain ⟨q,_,next⟩ := move a
  obtain ⟨b,D,lim,all⟩ := ha q
  have le : 2^2 ≤ D.card := by
    apply (next b).count bit
    rintro f ⟨⟨⟨hf,hx⟩,hp⟩,hq⟩
    rcases hf with rfl|⟨r,rfl⟩
    · contradiction
    exact ⟨r,all r hp hq,rfl⟩
  omega

#print axioms top_peels

end SampleCompression.SeedResearch.Exchange.Block
