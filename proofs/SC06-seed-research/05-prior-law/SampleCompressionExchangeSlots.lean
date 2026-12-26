import SampleCompressionExchangeBalance

/-! A finite block of binary rows. A separate column splits each group.
One positive observation per index singles out exactly that group.
After dropping any one such observation a whole group realizes either answer. -/
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

abbrev Group (I : Type) := Option (I × Bool)
abbrev Port := Bool × Option Bool
abbrev Key (I : Type) := I × Port
abbrev Row (I : Type) := Group I × Bool

def place (i : I) : Option Bool → Group I
  | none => none
  | some b => some (i,b)

def address (i₀ : I) : Group I → I × Option Bool
  | none => (i₀,none)
  | some (j,b) => (j,some b)

variable [DecidableEq I]

def tag (v : Group I) (i : I) : Option Bool :=
  match v with
  | none => none
  | some (j,b) => if i = j then some b else none

def mark (u : Group I) (i : I) (a : Option Bool) : Bool :=
  match a with
  | none => (tag u i).isNone
  | some b => match u with
    | none => false
    | some (j,c) => if i = j then decide (c = b) else true

def ask (u : Group I) (c : Bool) (i : I) (a : Option Bool) : Bool :=
  if u = place i a then c else
    match u with
    | none => a.getD false
    | some (_,b) => b

def bit (r : Row I) (p : Key I) : Bool :=
  if p.2.1 then ask r.1 r.2 p.1 p.2.2 else mark r.1 p.1 p.2.2

def key (v : Group I) (i : I) : Key I := (i,false,tag v i)

def pivot (i₀ : I) (v : Group I) : Key I :=
  ((address i₀ v).1,true,(address i₀ v).2)

def release (v : Group I) (i : I) (b : Bool) : Group I :=
  if tag v i = some b then none else some (i,b)

lemma key_inj (v : Group I) : Function.Injective (key v) :=
  fun _ _ he => congrArg Prod.fst he

lemma hit (v : Group I) (c : Bool) (i : I) : bit (v,c) (key v i) = true := by
  rcases v with _|⟨j,b⟩
  · rfl
  by_cases h : i = j <;> simp [bit,key,mark,tag,h]

lemma identify {u v : Group I} {c : Bool} (h : ∀ i, bit (u,c) (key v i) = true) : u = v := by
  rcases u with _|⟨i,a⟩ <;> rcases v with _|⟨j,b⟩
  · rfl
  · simpa [bit,key,mark,tag] using h j
  · simpa [bit,key,mark,tag] using h i
  by_cases he : i = j
  · subst j; simpa [bit,key,mark,tag] using h i
  simpa [bit,key,mark,tag,he] using h i

lemma split_here (v : Group I) (c : Bool) (i₀ : I) :
    bit (v,c) (pivot i₀ v) = c := by
  rcases v with _|⟨j,b⟩ <;> simp [bit,pivot,address,ask,place]

lemma split_there (v : Group I) (i₀ i : I) (b c : Bool) :
    bit (release v i b,c) (pivot i₀ v) = b := by
  rcases v with _|⟨j,a⟩
  · simp [release,tag,bit,pivot,ask,place,address]
  by_cases he : i = j
  · subst j
    cases b <;> cases a <;> simp [release,tag,bit,pivot,ask,place,address]
  simp [release,tag,bit,pivot,ask,place,address,he]

lemma other_hit (v : Group I) {i j : I} (ne : j ≠ i) (b c : Bool) :
    bit (release v i b,c) (key v j) = true := by
  rcases v with _|⟨k,a⟩
  · simp [release,tag,bit,key,mark,ne]
  by_cases he : i = k
  · subst k
    by_cases hb : a = b <;> simp [release,tag,bit,key,mark,ne,hb]
  by_cases hj : j = k <;> simp [release,tag,bit,key,mark,he,Ne.symm he,hj,ne]

#print axioms identify
#print axioms split_there
#print axioms other_hit

end SampleCompression.SeedResearch.Exchange.Block
