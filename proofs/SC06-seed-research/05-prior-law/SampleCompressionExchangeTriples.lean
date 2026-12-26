import SampleCompressionExchangeSlots

/-! Every three queried columns mention at most three indices.
All unmentioned indices collapse to one extra index, including for
the purpose of checking the additional zero row. -/
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

def Avoid (H : Set (X → Bool)) (x y z : X) :=
  ∃ a b c : Bool, ∀ g ∈ H, (g x,g y,g z) ≠ (a,b,c)

def Thin (H : Set (X → Bool)) := ∀ x y z, Avoid H x y z

set_option maxHeartbeats 2000000 in
theorem four :
    ∀ (j : Fin 2) (k : Fin 3) (p q s : Port),
    ∃ a b c : Bool, (false,false,false) ≠ (a,b,c) ∧
      ∀ r : Row (Fin 4), (bit r (0,p),bit r (j.castLE (by decide),q),
        bit r (k.castLE (by decide),s)) ≠ (a,b,c) := by
  decide +kernel

#print axioms four


variable [DecidableEq I]

def shrinkRow (f : I → Fin 4) (r : Row I) : Row (Fin 4) :=
  (r.1.map fun p => (f p.1,p.2), r.2)

lemma shrink_bit (f : I → Fin 4) {i : I} (hi : ∀ a, f a = f i ↔ a = i)
    (r : Row I) (p : Port) : bit (shrinkRow f r) (f i,p) = bit r (i,p) := by
  have hi' (a) : f i = f a ↔ i = a := by rw [eq_comm,hi,eq_comm]
  rcases r with ⟨_|⟨j,b⟩,c⟩ <;> rcases p with ⟨h,_|d⟩ <;>
    simp [shrinkRow,bit,mark,tag,ask,place,hi,hi']

def zeroRow (X : Type) : X → Bool := fun _ => false

def top (I : Type) [DecidableEq I] : Set (Key I → Bool) :=
  insert (zeroRow _) (Set.range bit)

lemma top_thin : Thin (top I) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ ⟨k,s⟩
  let f (a : I) : Fin 4 := if a = i then 0 else if a = j then 1 else if a = k then 2 else 3
  have hi (a) : f a = f i ↔ a = i := by
    by_cases e : a = i
    · simp [e]
    simp [f,e]; split_ifs <;> decide
  have hj (a) : f a = f j ↔ a = j := by
    by_cases eq : j = i
    · subst j; exact hi _
    by_cases e : a = j
    · simp [e]
    simp [f,eq,e]; split_ifs <;> decide
  have hk (a) : f a = f k ↔ a = k := by
    by_cases eq : k = i
    · subst k; exact hi _
    by_cases eq' : k = j
    · subst k; exact hj _
    by_cases e : a = k
    · simp [e]
    simp [f,eq,eq',e]; split_ifs <;> decide
  let j' : Fin 2 := ⟨(f j).val,by simp [f]; split_ifs <;> decide⟩
  let k' : Fin 3 := ⟨(f k).val,by simp [f]; split_ifs <;> decide⟩
  obtain ⟨a,b,c,n,h⟩ := four j' k' p q s
  refine ⟨a,b,c,?_⟩
  rintro _ (rfl|⟨r,rfl⟩)
  · exact n
  have e : (bit (shrinkRow f r) (0,p),bit (shrinkRow f r) (f j,q),
      bit (shrinkRow f r) (f k,s)) ≠ (a,b,c) := h (shrinkRow f r)
  rw [← show f i = 0 by simp [f],shrink_bit _ hi,shrink_bit _ hj,shrink_bit _ hk] at e
  exact e

#print axioms top_thin

end SampleCompression.SeedResearch.Exchange.Block
