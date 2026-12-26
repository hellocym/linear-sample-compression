import SampleCompressionGridObstruction
import SampleCompressionTreeCover

/-! Monotone levels preserve VC dimension and make disagreement trees
arbitrarily deep even after arbitrary queries to a constant target. -/
namespace SampleCompression.SeedResearch.Grid
open scoped Classical
variable {X : Type*} {d r L : ℕ}

def levels (H : Set (X → Bool)) (L : ℕ) : Set (X × Fin L → Bool) :=
  {g | (∀ x i j, i ≤ j → g (x,j) = true → g (x,i) = true) ∧
    ∀ t : X → Fin L, (fun x => g (x,t x)) ∈ H}

theorem levels_vc {H : Set (X → Bool)} (hd : VCAtMost H d) (hL : 0 < L) :
    VCAtMost (levels H L) d := by
  intro A hA
  have ord : ∀ x i j, (x,i) ∈ A → (x,j) ∈ A → i ≤ j := by
    intro x i j hi hj
    by_contra! hn
    obtain ⟨g,⟨hg,_⟩,hf⟩ := hA (fun z => decide (z.2 = i))
    have h1 := hf (x,i) hi
    have h2 := hf (x,j) hj
    simp [hn.ne] at h1 h2
    exact Bool.false_ne_true (h2.symm.trans (hg x j i hn.le h1))
  have hi : Set.InjOn Prod.fst (↑A : Set (X × Fin L)) := by
    rintro ⟨x,i⟩ ha ⟨y,j⟩ hb he
    change x = y at he
    subst y
    rw [le_antisymm (ord x i j ha hb) (ord x j i hb ha)]
  rw [← Finset.card_image_of_injOn hi]
  apply hd
  intro b
  have pick (x : X) : ∃ i, x ∈ A.image Prod.fst → (x,i) ∈ A := by
    by_cases hx : x ∈ A.image Prod.fst
    · obtain ⟨⟨y,i⟩,hy,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i,fun _ => hy⟩
    exact ⟨⟨0,hL⟩,fun h => (hx h).elim⟩
  choose t ht using pick
  obtain ⟨g,⟨_,hg⟩,hfit⟩ := hA (fun z => b z.1)
  exact ⟨_,hg t,fun x hx => hfit (x,t x) (ht x hx)⟩

/-- A linearly ordered list of distinct thresholds on a common allowed set. -/
lemma prefix_tree {P : Sample X → Prop} (D : X → Prop)
    (h : ℕ) (T : Sample X) (g : Fin (2^h) → X → Bool)
    (sep : ∀ a, ∃ x, D x ∧ ∀ j, g j x = decide (a < j))
    (fit : ∀ j, Fits (g j) T) (sub : ∀ p ∈ T, D p.1)
    (hp : ∀ j U, Fits (g j) U → (∀ p ∈ U, D p.1) → P U) : TestTree P h T := by
  induction h generalizing T with
  | zero =>
    rw [TestTree]
    exact hp ⟨0,by simp⟩ T (fit _) sub
  | succ h ih =>
    have size : 2^(h+1) = 2^h + 2^h := by rw [pow_succ]; omega
    have pos : 0 < 2^h := by positivity
    let a : Fin (2^(h+1)) := ⟨2^h-1,by omega⟩
    let lo : Fin (2^h) → Fin (2^(h+1)) := fun j => ⟨j.val,by omega⟩
    let hi : Fin (2^h) → Fin (2^(h+1)) := fun j => ⟨2^h+j.val,by omega⟩
    obtain ⟨x,hx,he⟩ := sep a
    have hl (j) : g (lo j) x = false := by
      rw [he]
      exact decide_eq_false (by simp only [Fin.lt_def,lo,a]; omega)
    have hr (j) : g (hi j) x = true := by
      rw [he]
      exact decide_eq_true (by simp only [Fin.lt_def,hi,a]; omega)
    let z : Fin (2^h) := ⟨0,pos⟩
    have step (e : Fin (2^h) → Fin (2^(h+1))) (ho : StrictMono e)
        (b : Bool) (hb : ∀ j, g (e j) x = b) : TestTree P h (insert (x,b) T) := by
      refine ih _ (fun j => g (e j)) ?_ ?_ ?_ (fun j => hp (e j))
      · intro i
        obtain ⟨y,hy,hy'⟩ := sep (e i)
        exact ⟨y,hy,fun j => by simp [hy',ho.lt_iff_lt]⟩
      · intro j y c h
        rcases Finset.mem_insert.mp h with h | h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact hb j
        exact fit _ y c h
      intro p h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hx
      exact sub p h
    rw [TestTree]
    exact ⟨x,fun h => Bool.false_ne_true ((fit (hi z) x false h).symm.trans (hr z)),
      fun h => Bool.false_ne_true ((hl z).symm.trans (fit (lo z) x true h)),
      step lo (fun _ _ h => h) false hl,step hi (fun _ _ h => Nat.add_lt_add_left h _) true hr⟩

def residual (H : Set (X → Bool)) (f : X → Bool) (b : Bool) (K : Finset X)
    (T : Sample X) : Prop :=
  (∀ p ∈ T, f p.1 ≠ b ∧ p.1 ∉ K) ∧ Realizable {g | g ∈ H ∧ ∀ x ∈ K, g x = b} T

lemma majority (h : ℕ) (f : Fin (2^h*2) → Bool) :
    ∃ b : Bool, ∃ t : Fin (2^h) → Fin (2^h*2), StrictMono t ∧ ∀ j, f (t j) = b := by
  let I := (Finset.univ : Finset (Fin (2^h*2)))
  have many : ∃ b, 2^h ≤ (I.filter (fun i => f i = b)).card := by
    by_cases hh : 2^h ≤ (I.filter (fun i => f i = true)).card
    · exact ⟨true,hh⟩
    have he := Finset.card_filter_add_card_filter_not (s := I) (fun i => f i = true)
    have hn : I.card = 2^h*2 := by simp [I]
    have eq : I.filter (fun i => ¬ f i = true) = I.filter (fun i => f i = false) := by
      ext i
      cases e : f i <;> simp [e]
    rw [eq] at he
    exact ⟨false,by omega⟩
  obtain ⟨b,hb⟩ := many
  let A := I.filter fun i => f i = b
  refine ⟨b,fun j => A.orderEmbOfFin rfl (Fin.castLE hb j),?_,?_⟩
  · exact (A.orderEmbOfFin rfl).strictMono.comp
      (show StrictMono (Fin.castLE hb) from fun _ _ hlt => hlt)
  exact fun j => (Finset.mem_filter.mp (A.orderEmbOfFin_mem rfl (Fin.castLE hb j))).2

abbrev Tower (d r h : ℕ) := Point d (2*r+1) × Fin (2^h*2)
def tower (d r h : ℕ) := levels (family d (2*r+1)) (2^h*2)

theorem tower_vc (hd : 4 ≤ d) (r h : ℕ) : VCAtMost (tower d r h) d :=
  levels_vc (vc hd _) (by positivity)

/-- Even retaining arbitrary points of the constant target cannot bound
the adaptive depth of the whole consistent version space on disagreements. -/
theorem tower_obstruction (hd : 4 ≤ d) (r h : ℕ) (f : Tower d r h → Bool) :
    ∃ b : Bool, (fun _ => b) ∈ tower d r h ∧ ∀ K : Finset (Tower d r h), K.card ≤ r →
      TestTree (residual (tower d r h) f b K) h ∅ := by
  choose a t ht he using fun x => majority h (fun j => f (x,j))
  obtain ⟨b,hb,hgrid⟩ := obstruction d r a
  refine ⟨b,⟨fun _ _ _ _ hy => hy,fun _ => hb⟩,?_⟩
  intro K hk
  obtain ⟨U,hu,ha,hfree,_⟩ := hgrid (K.image Prod.fst) (Finset.card_image_le.trans hk)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  let g (j : Fin (2^h)) (p : Tower d r h) :=
    if p.1 = x then decide (p.2 < t x j) else b
  have hg (j) : g j ∈ tower d r h := by
    constructor
    · intro z i k hik he'
      by_cases hz : z = x
      · simp [g,hz] at he' ⊢
        exact lt_of_le_of_lt hik he'
      simpa [g,hz] using he'
    intro s
    apply hfree
    intro y hy
    have hn : y ≠ x := by rintro rfl; exact hy hx
    simp [g,hn]
  have away (p : Tower d r h) (hp : p.1 = x) : p ∉ K := fun hk' =>
    (ha x hx).2 (Finset.mem_image.mpr ⟨p,hk',hp⟩)
  refine prefix_tree (fun p => f p ≠ b ∧ p ∉ K) h ∅ g ?_ (by simp [Fits]) (by simp) ?_
  · intro i
    refine ⟨(x,t x i),⟨by rw [he]; exact (ha x hx).1,away _ rfl⟩,?_⟩
    intro j
    simp [g,(ht x).lt_iff_lt]
  intro j V hfit hs
  refine ⟨hs,g j,⟨hg _,?_⟩,hfit⟩
  intro p hp
  simp [g,show p.1 ≠ x from fun hh => away p hh hp]

#print axioms tower_vc
#print axioms tower_obstruction

end SampleCompression.SeedResearch.Grid
