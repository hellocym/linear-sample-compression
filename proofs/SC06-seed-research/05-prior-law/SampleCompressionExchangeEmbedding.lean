import SampleCompressionExchangePlant

/-! The block is still available after fixing one observation
if a suitable child has the prescribed label. -/
namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

structure Shows (H : Set (X → Bool)) (J : Set (Y → Bool)) (e : Y ↪ X) : Prop where
  down : ∀ f ∈ H, f ∘ e ∈ J
  up : ∀ g ∈ J, ∃ f ∈ H, f ∘ e = g

variable [DecidableEq I] {J : Set (Y → Bool)} {H : Set (X → Bool)}
variable {e : Domain I Y ↪ X}

def point (e : Domain I Y ↪ X) (p : Key I) := e (.inl p)

def enter (e : Domain I Y ↪ X) (r : Row I) : Y ↪ X :=
  ⟨fun y => e (.inr (r,y)),fun _ _ he =>
    (Prod.mk.inj (Sum.inr.inj (e.injective he))).2⟩

lemma Shows.child (h : Shows H (plant I J) e) (hz : zeroRow _ ∈ J)
    (r : Row I) (p : Key I) (b : Bool) (he : bit r p = b) :
    Shows (version H {(point e p,b)}) J (enter e r) := by
  constructor
  · intro f hf
    obtain h0|⟨s,g,hg,eq⟩ := h.down _ hf.1
    · have eq : f ∘ enter e r = zeroRow _ :=
        funext fun y => congrFun h0 (.inr (r,y))
      rwa [eq]
    have val (y : Y) :
        (f ∘ enter e r) y = (if r = s then g y else false) :=
      congrFun eq (.inr (r,y))
    by_cases rs : r = s
    · have he' : f ∘ enter e r = g := funext fun y => by simpa only [ite_eq_left rs] using val y
      rwa [he']
    have he' : f ∘ enter e r = zeroRow _ :=
      funext fun y => by simpa only [ite_eq_right rs,zeroRow] using val y
    rwa [he']
  intro g hg
  obtain ⟨f,hf,eq⟩ := h.up _ (show path r g ∈ plant I J from Or.inr ⟨r,g,hg,rfl⟩)
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · intro x c hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hx)
    exact (congrFun eq (.inl p)).trans he
  exact funext fun y => (congrFun eq (.inr (r,y))).trans (by simp [path])

def obs (e : Domain I Y ↪ X) (v : Group I) (i : I) : X × Bool :=
  (point e (key v i),true)

noncomputable def center [Fintype I] (e : Domain I Y ↪ X) (v : Group I) :=
  Finset.univ.image (obs e v)

variable [Fintype I]

omit [Fintype I] in
lemma obs_inj (e : Domain I Y ↪ X) (v : Group I) : Function.Injective (obs e v) :=
  fun _ _ he => key_inj v (Sum.inl.inj (e.injective (congrArg Prod.fst he)))

lemma width (e : Domain I Y ↪ X) (v : Group I) :
    (center e v).card = Fintype.card I := by
  rw [center,Finset.card_image_of_injective _ (obs_inj e v),Finset.card_univ]

lemma free (e : Domain I Y ↪ X) (v : Group I) (i₀ : I) :
    Fresh (center e v) (point e (pivot i₀ v)) := by
  intro b hb
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hb
  have eq : key v i = pivot i₀ v := Sum.inl.inj (e.injective (congrArg Prod.fst he))
  exact Bool.false_ne_true (congrArg (fun p => p.2.1) eq)

lemma fit_center {f : X → Bool} {v : Group I} :
    Fits f (center e v) ↔ ∀ i, f (point e (key v i)) = true := by
  constructor
  · exact fun h i => h _ _ (Finset.mem_image_of_mem (obs e v) (Finset.mem_univ i))
  intro h x b hx
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm
  exact h i

lemma Shows.where_center (h : Shows H (plant I J) e) (i₀ : I)
    {v : Group I} {f : X → Bool} (hf : f ∈ version H (center e v)) :
    ∃ c, ∀ p, f (point e p) = bit (v,c) p := by
  have fit := fit_center.mp hf.2
  obtain h0|⟨⟨u,b⟩,g,_,eq⟩ := h.down _ hf.1
  · have hh : f (point e (key v i₀)) = false := congrFun h0 (.inl _)
    exact (Bool.false_ne_true (hh.symm.trans (fit _))).elim
  have he : u = v := identify (c := b) (fun i =>
    (congrFun eq (.inl (key v i))).symm.trans (fit _))
  subst u
  exact ⟨b,fun p => congrFun eq (.inl p)⟩

#print axioms Shows.child
#print axioms Shows.where_center

end SampleCompression.SeedResearch.Exchange.Block
