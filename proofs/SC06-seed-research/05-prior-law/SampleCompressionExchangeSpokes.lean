import SampleCompressionExchangeApply

/-! A local core forces both large trace counts and a large star.
The star condition can be used even for infinitely many local traces. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

variable {Z : Set X}

def HasStar (H : Set (X → Bool)) (U : Finset X) :=
  ∃ g ∈ H, ∀ x ∈ U, ∃ f ∈ H, f x ≠ g x ∧ ∀ y ∈ U, y ≠ x → f y = g y

lemma spoke [Fintype X] {z : X} (mv : Move H F V z)
    (hm : ∀ T ∈ F, (version H V).toFinset.card ≤ (version H T).toFinset.card)
    {g : X → Bool} (fit : Fits g V) {x : X} {b : Bool} (hp : (x,b) ∈ V) (c : Bool) :
    ∃ f ∈ H, f z = c ∧ f x ≠ g x ∧ ∀ y ∈ dom V, y ≠ x → f y = g y := by
  let T := swapIn V (x,b) z c
  have le := hm T ((mv.2 c).2 _ hp)
  obtain ⟨u,hu,fu⟩ := (mv.2 (!c)).1
  have out : u ∉ (version H T).toFinset := by
    intro e
    have eq := (Set.mem_toFinset.mp e).2 z c (Finset.mem_insert_self _ _)
    have ne := fu z (!c) (Finset.mem_insert_self _ _)
    rw [eq] at ne
    cases c <;> contradiction
  have hsub : ¬ (version H T).toFinset ⊆ (version H V).toFinset := by
    intro hs
    have m : u ∈ version H V :=
      ⟨hu,fun _ _ e => fu _ _ (Finset.mem_insert_of_mem e)⟩
    exact out ((Finset.eq_of_subset_of_card_le hs le).symm ▸ Set.mem_toFinset.mpr m)
  obtain ⟨f,hf,nf⟩ := Finset.not_subset.mp hsub
  obtain ⟨hf,ff⟩ := Set.mem_toFinset.mp hf
  have rest (y : X) (c : Bool) (hy : (y,c) ∈ V) (ne : (y,c) ≠ (x,b)) : f y = c :=
    ff _ _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hy⟩))
  refine ⟨f,hf,ff z c (Finset.mem_insert_self _ _),?_,?_⟩
  · intro e
    apply nf
    refine Set.mem_toFinset.mpr ⟨hf,fun y c hy => ?_⟩
    by_cases eq : (y,c) = (x,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact e.trans (fit _ _ hp)
    exact rest y c hy eq
  intro y hy ne
  obtain ⟨⟨y,c⟩,mem,rfl⟩ := Finset.mem_image.mp hy
  exact (rest _ _ mem (fun eq => ne (congrArg Prod.fst eq))).trans (fit _ _ mem).symm

lemma star_of_min [Fintype X] {z : X} (mv : Move H F V z)
    (hm : ∀ T ∈ F, (version H V).toFinset.card ≤ (version H T).toFinset.card) :
    HasStar (either H (dom V) z) (dom V) := by
  have ex (c) : ∃ g ∈ H, g z = c ∧ Fits g V := by
    obtain ⟨g,hg,fg⟩ := (mv.2 c).1
    exact ⟨g,hg,fg _ _ (Finset.mem_insert_self _ _),
      fun _ _ e => fg _ _ (Finset.mem_insert_of_mem e)⟩
  obtain ⟨g,hg,_,fit⟩ := ex false
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · intro c
    obtain ⟨g',hg',hz,hf⟩ := ex c
    refine ⟨g',hg',hz,label_eq.mpr ?_⟩
    intro y hy
    obtain ⟨⟨y,b⟩,mem,rfl⟩ := Finset.mem_image.mp hy
    exact (hf _ _ mem).trans (fit _ _ mem).symm
  intro x hx
  obtain ⟨⟨x,b⟩,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨f,hf,_,ne,agree⟩ := spoke mv hm fit hp false
  refine ⟨f,⟨hf,?_⟩,ne,agree⟩
  intro c
  obtain ⟨u,hu,hz,nu,eq⟩ := spoke mv hm fit hp c
  refine ⟨u,hu,hz,label_eq.mpr ?_⟩
  intro y hy
  by_cases same : y = x
  · subst y
    have un : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
    exact un _ _ _ nu ne
  exact (eq y hy same).trans (agree y hy same).symm

lemma local_star [Fintype X] (h : Core H k F) (hz : MovesIn H F Z) :
    ∃ U : Finset X, (↑U : Set X) ⊆ Z ∧ U.card = k ∧
      ∃ z ∈ Z, z ∉ U ∧ HasStar (either H U z) U := by
  obtain ⟨G,hg,moves,good⟩ := clean h hz
  obtain ⟨V,hv,hm⟩ := Finset.exists_min_image G
    (fun T => (version H T).toFinset.card) hg.nonempty
  obtain ⟨z,hz,mv⟩ := moves V hv
  refine ⟨dom V,?_,(dom_card (hg.legal _ hv).1).trans (hg.legal _ hv).2,
    z,hz,fresh_out mv.1 Finset.Subset.rfl,star_of_min mv hm⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  exact good _ hv _ hp

open Compactness

lemma star_map {Y : Finset X} {U : Finset ↥Y} (h : HasStar (Restrict H Y) U) :
    HasStar H (U.map (up Y)) := by
  obtain ⟨_,⟨g,hg,rfl⟩,hs⟩ := h
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨_,⟨f,hf,rfl⟩,ne,eq⟩ := hs y hy
  refine ⟨f,hf,ne,?_⟩
  intro z hz zn
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
  exact eq w hw (fun e => zn (congrArg (up Y) e))

lemma star_lift {Y : Finset X} {U : Finset ↥Y} {z : ↥Y}
    (h : HasStar (either (Restrict H Y) U z) U) :
    HasStar (either H (U.map (up Y)) (up Y z)) (U.map (up Y)) := by
  have sub : either (Restrict H Y) U z ⊆
      Restrict (either H (U.map (up Y)) (up Y z)) Y := by
    rintro _ ⟨⟨g,hg,rfl⟩,split⟩
    refine ⟨g,⟨hg,fun b => ?_⟩,rfl⟩
    obtain ⟨_,⟨f,hf,rfl⟩,hb,eq⟩ := split b
    refine ⟨f,hf,hb,label_eq.mpr ?_⟩
    intro y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
    exact label_eq.mp eq w hw
  apply star_map
  obtain ⟨g,hg,ex⟩ := h
  refine ⟨g,sub hg,fun x hx => ?_⟩
  obtain ⟨f,hf,ne,eq⟩ := ex _ hx
  exact ⟨f,sub hf,ne,eq⟩

#print axioms local_star
#print axioms star_lift

end SampleCompression.SeedResearch.Exchange
