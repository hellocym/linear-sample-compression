import SampleCompressionExchangeTriples

/-! Rows follow one branch. All columns off the selected branch
are zero, so no two locations in different blocks can be shattered. -/
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

lemma Thin.vc {H : Set (X → Bool)} (h : Thin H) : VCAtMost H 2 := by
  intro S hs
  by_contra! more
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp more
  obtain ⟨a,b,c,miss⟩ := h x y z
  obtain ⟨f,hf,eq⟩ := hs (fun u => if u = x then a else if u = y then b else c)
  apply miss _ hf
  simp [eq _ hx,eq _ hy,eq _ hz,Ne.symm xy,Ne.symm xz,Ne.symm yz]

lemma Avoid.rotate {H : Set (X → Bool)} {x y z : X} (h : Avoid H x y z) :
    Avoid H y z x := by
  obtain ⟨a,b,c,miss⟩ := h
  refine ⟨b,c,a,fun g hg he => miss _ hg ?_⟩
  simp only [Prod.mk.injEq] at he ⊢
  exact ⟨he.2.2,he.1,he.2.1⟩

lemma forced {H : Set (X → Bool)} {x y : X} (z : X) (c : Bool)
    (h : ∀ g ∈ H, g x = true → g y = c) : Avoid H x y z := by
  refine ⟨true,!c,false,fun g hg he => ?_⟩
  simp only [Prod.mk.injEq] at he
  have eq := (h g hg he.1).symm.trans he.2.1
  cases c <;> contradiction

abbrev Domain (I Y : Type) := Key I ⊕ (Row I × Y)

variable [DecidableEq I] {J : Set (Y → Bool)}

def path (r : Row I) (g : Y → Bool) : Domain I Y → Bool
  | .inl p => bit r p
  | .inr (s,y) => if s = r then g y else false

def plant (I : Type) [DecidableEq I] (J : Set (Y → Bool)) : Set (Domain I Y → Bool) :=
  {f | f = zeroRow _ ∨ ∃ r, ∃ g ∈ J, f = path r g}

lemma active {f : Domain I Y → Bool} (hf : f ∈ plant I J)
    {r : Row I} {y : Y} (hy : f (.inr (r,y)) = true) :
    ∃ g ∈ J, f = path r g := by
  rcases hf with rfl|⟨s,g,hg,rfl⟩
  · contradiction
  by_cases eq : r = s
  · exact ⟨g,hg,by rw [eq]⟩
  simp [path,eq] at hy

lemma mixed (r : Row I) (y : Y) (p : Key I) (z : Domain I Y) :
    Avoid (plant I J) (.inr (r,y)) (.inl p) z := by
  apply forced _ (bit r p)
  intro f hf hy
  obtain ⟨g,_,rfl⟩ := active hf hy
  rfl

lemma siblings (r s : Row I) (ne : r ≠ s) (y v : Y) (z : Domain I Y) :
    Avoid (plant I J) (.inr (r,y)) (.inr (s,v)) z := by
  apply forced _ false
  intro f hf hy
  obtain ⟨g,_,rfl⟩ := active hf hy
  simp [path,Ne.symm ne]

lemma above (p q s : Key I) : Avoid (plant I J) (.inl p) (.inl q) (.inl s) := by
  obtain ⟨a,b,c,miss⟩ := top_thin p q s
  refine ⟨a,b,c,?_⟩
  rintro _ (rfl|⟨r,g,_,rfl⟩)
  · exact miss (zeroRow _) (Set.mem_insert _ _)
  exact miss (bit r) (Set.mem_insert_of_mem _ (Set.mem_range_self _))

lemma below_branch (hj : Thin J) (hz : zeroRow _ ∈ J) (r s t : Row I) (u v w : Y) :
    Avoid (plant I J) (.inr (r,u)) (.inr (s,v)) (.inr (t,w)) := by
  by_cases rs : r = s
  swap
  · exact siblings r s rs u v _
  subst s
  by_cases rt : r = t
  swap
  · exact (siblings r t rt v w _).rotate.rotate
  subst t
  obtain ⟨a,b,c,miss⟩ := hj u v w
  refine ⟨a,b,c,?_⟩
  rintro _ (rfl|⟨s,g,hg,rfl⟩)
  · exact miss _ hz
  by_cases eq : r = s
  · simpa [path,eq] using miss _ hg
  simpa [path,eq,zeroRow] using miss _ hz

lemma plant_thin (hj : Thin J) (hz : zeroRow _ ∈ J) : Thin (plant I J) := by
  rintro (p|⟨r,u⟩) (q|⟨s,v⟩) (w|⟨t,y⟩)
  · exact above p q w
  · exact (mixed t y p _).rotate
  · exact (mixed s v w _).rotate.rotate
  · exact (mixed t y p _).rotate
  · exact mixed r u q _
  · exact mixed r u q _
  · exact (mixed s v w _).rotate.rotate
  exact below_branch hj hz _ _ _ _ _ _

#print axioms plant_thin

end SampleCompression.SeedResearch.Exchange.Block
