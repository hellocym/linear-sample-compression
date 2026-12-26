import SampleCompressionTreeCover
import SampleCompressionStableMeet

/-! There can be far more necessary seed domains than hypotheses,
even with a bounded tree budget and a sharp d-point scheme. -/
namespace SampleCompression.SeedResearch.SeedCount
open scoped Classical
universe u
variable {X : Type u} {H : Set (X → Bool)} {s d n L : ℕ}

/-- Each possible last positive supplies a list of predictors. Above
its level all predictions are negative. -/
def PrefixList (H : Set (X → Bool)) (level : X → ℕ) (p : X → Fin s → X → Bool) : Prop :=
  ∀ g ∈ H, ∀ z, g z = true → ∃ i, ∀ x, p z i x = (decide (level x ≤ level z) && g x)

theorem prefix_vc {level : X → ℕ} {p : X → Fin s → X → Bool}
    (hp : PrefixList H level p) (hs : s < 2^d) : VCAtMost H d := by
  intro A ha
  by_contra! hn
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image A level (Finset.card_pos.mp (by omega))
  let U := A.erase z
  let v (i : Fin s) (x : ↥U) := p z i x.val
  have hv : Function.Surjective v := by
    intro b
    let a (x : X) := if hx : x ∈ U then b ⟨x,hx⟩ else true
    obtain ⟨g,hg,hfit⟩ := ha a
    have ht : g z = true := by simpa [a,U] using hfit z hz
    obtain ⟨i,hi⟩ := hp g hg z ht
    refine ⟨i,?_⟩
    funext x
    have hx : x.val ∈ A := (Finset.mem_erase.mp x.property).2
    simp [v,hi,hmax _ hx,hfit _ hx,a,x.property]
  have hh := Fintype.card_le_of_surjective v hv
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin] at hh
  have hc : d ≤ U.card := by unfold U; rw [Finset.card_erase_of_mem hz]; omega
  exact hs.not_ge ((Nat.pow_le_pow_right (by decide) hc).trans hh)

def Last (level : X → ℕ) (S K : Sample X) : Prop :=
  (K = ∅ ∧ ∀ x, (x,true) ∉ S) ∨
  ∃ z, K = {(z,true)} ∧ (z,true) ∈ S ∧ ∀ x, (x,true) ∈ S → level x ≤ level z

lemma last_key (level : X → ℕ) :
    ∃ key : Sample X → Sample X, ∀ S, Last level S (key S) ∧ key S ⊆ S ∧
      (key S).card ≤ 1 ∧ ∀ U, key S ⊆ U → U ⊆ S → key U = key S := by
  have ex (S : Sample X) : ∃ K, Last level S K := by
    let P := S.filter fun z => z.2 = true
    by_cases h : P.Nonempty
    · obtain ⟨⟨z,b⟩,hz,hm⟩ := Finset.exists_max_image P (fun a => level a.1) h
      obtain ⟨hz,hb⟩ := Finset.mem_filter.mp hz
      change b = true at hb
      subst b
      exact ⟨_,Or.inr ⟨z,rfl,hz,fun x hx => hm (x,true) (Finset.mem_filter.mpr ⟨hx,rfl⟩)⟩⟩
    exact ⟨∅,Or.inl ⟨rfl,fun x hx => h ⟨(x,true),Finset.mem_filter.mpr ⟨hx,rfl⟩⟩⟩⟩
  have st : ∀ S K U, Last level S K → K ⊆ U → U ⊆ S →
      Last level U K ∧ ∀ V, Last level U V → Last level S V := by
    rintro S K U (⟨rfl,hn⟩ | ⟨z,rfl,hz,hm⟩) hk hu
    · refine ⟨Or.inl ⟨rfl,fun x hx => hn _ (hu hx)⟩,?_⟩
      rintro V (⟨rfl,_⟩ | ⟨x,_,hx,_⟩)
      · exact Or.inl ⟨rfl,hn⟩
      exact (hn x (hu hx)).elim
    have hz' := Finset.singleton_subset_iff.mp hk
    refine ⟨Or.inr ⟨z,rfl,hz',fun x hx => hm x (hu hx)⟩,?_⟩
    rintro V (⟨_,hn⟩ | ⟨x,rfl,hx,hm'⟩)
    · exact (hn _ hz').elim
    exact Or.inr ⟨x,rfl,hu hx,fun y hy => (hm y hy).trans (hm' z hz')⟩
  obtain ⟨key,hk⟩ := stable_choice _ st
  refine ⟨key,fun S => ?_⟩
  obtain ⟨h1,h2⟩ := hk S (ex S)
  refine ⟨h1,?_,?_,h2⟩
  · rcases h1 with ⟨he,_⟩ | ⟨z,he,hz,_⟩
    · simp [he]
    simp [he,hz]
  rcases h1 with ⟨he,_⟩ | ⟨z,he,_,_⟩ <;> simp [he]

theorem prefix_compress {level : X → ℕ} {p : X → Fin s → X → Bool}
    (hp : PrefixList H level p) (hpos : 0 < s) (hs : s < 2^(d+1)) :
    Compressible H (d+1) := by
  obtain ⟨key,hk⟩ := last_key level
  let q (K : Sample X) (i : Fin s) : X → Bool :=
    if h : K.Nonempty then p (Classical.choose h).1 i else fun _ => false
  rw [Nat.add_comm]
  apply stable_residual_compress key (fun K => Set.range (q K))
  · intro S hr
    obtain ⟨ht,hsub,hc,hst⟩ := hk S
    refine ⟨hsub,hc,hst,?_⟩
    obtain ⟨g,hg,hfit⟩ := hr
    rcases ht with ⟨he,hn⟩ | ⟨z,he,hz,hm⟩
    · rw [he]
      refine ⟨_,⟨⟨0,hpos⟩,rfl⟩,?_⟩
      intro x b hx
      cases b
      · simp [q]
      exact (hn _ (Finset.mem_sdiff.mp hx).1).elim
    obtain ⟨i,hi⟩ := hp g hg z (hfit z true hz)
    have hh : (key S).Nonempty := ⟨_,by rw [he]; exact Finset.mem_singleton_self _⟩
    have hz' : Classical.choose hh = (z,true) := by
      have hmem := Classical.choose_spec hh
      exact Finset.mem_singleton.mp (he.subset hmem)
    refine ⟨_,⟨i,rfl⟩,?_⟩
    intro x b hx
    have hx' := (Finset.mem_sdiff.mp hx).1
    simp only [q,dite_eq_left hh,hz',hi,hfit x b hx']
    cases b
    · simp
    simp [hm x hx']
  intro K
  apply compress_of_no_tree
  intro h
  have he : TestTree (fun T => ∃ i, Fits (q K i) T) (d+1) ∅ := by
    refine h.transfer (m := d+1) (by simp) ?_
    rintro T _ ⟨_,⟨i,rfl⟩,hf⟩
    exact ⟨i,hf⟩
  have hh := (tree_counts _ he).trans (Finset.card_le_univ _)
  rw [Fintype.card_fin] at hh
  exact hs.not_ge hh

#print axioms prefix_vc
#print axioms prefix_compress

abbrev Line (s n : ℕ) := Fin s → Fin n
abbrev Point (s n L : ℕ) := Line s n × Fin L
abbrev Index (s n L : ℕ) := Fin s × Fin n × Fin (L+1)

def row (a : Index s n L) (x : Point s n L) : Bool :=
  decide (x.1 a.1 = a.2.1 ∧ x.2.val < a.2.2.val)

def family (s n L : ℕ) : Set (Point s n L → Bool) := Set.range row

def clipRow (z : Point s n L) (i : Fin s) (x : Point s n L) : Bool :=
  decide (x.2.val ≤ z.2.val ∧ x.1 i = z.1 i)

theorem has_prefix (s n L : ℕ) :
    PrefixList (family s n L) (fun x => x.2.val) clipRow := by
  rintro _ ⟨a,rfl⟩ z hz
  obtain ⟨he,hl⟩ := of_decide_eq_true hz
  refine ⟨a.1,fun x => ?_⟩
  by_cases hx : x.2.val ≤ z.2.val
  · simp [clipRow,row,hx,he,lt_of_le_of_lt hx hl]
  simp [clipRow,row,hx]

theorem vc (hs : s < 2^d) (n L : ℕ) : VCAtMost (family s n L) d :=
  prefix_vc (has_prefix _ _ _) hs

theorem compress (hpos : 0 < s) (hs : s < 2^(d+1)) (n L : ℕ) :
    Compressible (family s n L) (d+1) :=
  prefix_compress (has_prefix _ _ _) hpos hs

theorem distinguish (hpos : 0 < s) (x y : Point s n L)
    (h : ∀ g ∈ family s n L, g x = g y) : x = y := by
  have le (p q : Point s n L) (he : ∀ g ∈ family s n L, g p = g q) (i : Fin s) :
      q.1 i = p.1 i ∧ q.2.val ≤ p.2.val := by
    let a : Index s n L := (i,p.1 i,⟨p.2.val+1,by omega⟩)
    have eq : row a q = true := by rw [← he (row a) ⟨a,rfl⟩]; simp [row,a]
    exact of_decide_eq_true eq
  let i : Fin s := ⟨0,hpos⟩
  exact Prod.ext (funext fun j => (le _ _ h j).1.symm)
    (Fin.ext (le_antisymm (le y x (fun g hg => (h _ hg).symm) i).2 (le x y h i).2))

theorem size (s n L : ℕ) :
    (Finset.univ.image (row (s := s) (n := n) (L := L))).card ≤ s*(n*(L+1)) := by
  apply Finset.card_image_le.trans
  simp [Index,Fintype.card_prod]

theorem exact_vc (hs : s = 2^d-1) (hn : 2 ≤ n) (hL : 0 < L) (hd : 0 < d) :
    ∃ A, Shatters (family s n L) A ∧ A.card = d := by
  let P := (Finset.univ : Finset (Fin d → Bool)).erase (fun _ => false)
  have hp : Fintype.card ↥P = s := by
    simp [P,hs]
  let e := Fintype.equivFinOfCardEq hp
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let x (i : Fin d) : Point s n L :=
    (fun j => if (e.symm j).val i then a else b,⟨0,hL⟩)
  have repr (l : Fin d → Bool) : ∃ g ∈ family s n L, ∀ i, g (x i) = l i := by
    by_cases he : l = (fun _ => false)
    · have hsp : 0 < s := by
        have : 1 < 2^d := one_lt_pow₀ (by decide) hd.ne'
        omega
      let c : Index s n L := (⟨0,hsp⟩,a,0)
      exact ⟨row c,⟨c,rfl⟩,fun i => by simp [he,row,c]⟩
    let p : ↥P := ⟨l,Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩⟩
    let c : Index s n L := (e p,a,⟨1,by omega⟩)
    refine ⟨row c,⟨c,rfl⟩,fun i => ?_⟩
    have hh : b ≠ a := by simp [a,b,Fin.ext_iff]
    cases ht : l i <;> simp [row,x,c,p,ht,hh]
  have hi : Function.Injective x := by
    intro i j he
    obtain ⟨g,_,hg⟩ := repr (fun k => decide (k = j))
    have hh := hg i
    rw [he,hg j] at hh
    simpa using hh
  refine ⟨Finset.univ.image x,?_,by simp [Finset.card_image_of_injective _ hi]⟩
  intro l
  obtain ⟨g,hg,hfit⟩ := repr (fun i => l (x i))
  refine ⟨g,hg,?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact hfit i

#print axioms vc
#print axioms compress
#print axioms exact_vc

end SampleCompression.SeedResearch.SeedCount
