import SampleCompressionExchangeSmall

/-! Attach arbitrarily many children without increasing the bound,
provided a positive label in a child fixes all the other coordinates. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical

theorem PositivePeels.join {X A B R : Type} {k : ℕ}
    {H : Set (X → Bool)} {G : Set (A → Bool)} {J : R → Set (B → Bool)}
    (head : PositivePeels G k) (children : ∀ r, PositivePeels (J r) k)
    (u : A → X) (v : R → B → X)
    (cover : ∀ x, x ∈ Set.range u ∨ ∃ r, x ∈ Set.range (v r))
    (initial : ∀ f ∈ H, f ∘ u ∈ G)
    (localRows : ∀ r y, ∀ f ∈ H, f (v r y) = true → f ∘ v r ∈ J r)
    (outside : ∀ r y, ∀ f ∈ H, f (v r y) = true → ∀ g ∈ H, g (v r y) = true →
      ∀ x, f x ≠ g x → x ∈ Set.range (v r)) :
    PositivePeels H k := by
  intro Z ne
  by_cases ex : ∃ r, (v r ⁻¹' Z).Nonempty
  · obtain ⟨r,hr⟩ := ex
    refine (children r).at_image (v r) hr (fun y _ => localRows r y) ?_
    exact fun y _ f hf ef g hg eg x _ => outside r y f hf ef g hg eg x
  have sub : Z ⊆ Set.range u := by
    intro x hx
    rcases cover x with e | ⟨r,y,rfl⟩
    · exact e
    exact (ex ⟨r,y,hx⟩).elim
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,rfl⟩ := sub hx
  exact head.at_image u ⟨y,hx⟩ (fun _ _ f hf _ => initial f hf)
    (fun _ _ _ _ _ _ _ _ _ hz _ => sub hz)

#print axioms PositivePeels.join

end SampleCompression.SeedResearch.Exchange

namespace SampleCompression.SeedResearch.Exchange.Block
open scoped Classical
variable {I X Y : Type}

variable [DecidableEq I] {J : Set (Y → Bool)}

theorem plant_peels (hj : PositivePeels J 4) : PositivePeels (plant I J) 4 := by
  refine PositivePeels.join (R := Row I) (J := fun _ => J) top_peels
    (fun _ => hj) Sum.inl (fun r y => Sum.inr (r,y)) ?_ ?_ ?_ ?_
  · rintro (p|⟨r,y⟩)
    · exact Or.inl ⟨p,rfl⟩
    exact Or.inr ⟨r,y,rfl⟩
  · rintro _ (rfl|⟨r,g,_,rfl⟩)
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨r,rfl⟩
  · intro r y f hf pos
    obtain ⟨g,hg,rfl⟩ := active hf pos
    have eq : path r g ∘ (fun z => Sum.inr (r,z)) = g := by
      funext z
      simp [path]
    rwa [eq]
  intro r y f hf pos g hg pos' x diff
  obtain ⟨a,_,rfl⟩ := active hf pos
  obtain ⟨b,_,rfl⟩ := active hg pos'
  rcases x with p|⟨s,z⟩
  · exact (diff rfl).elim
  by_cases same : s = r
  · subst s; exact ⟨z,rfl⟩
  simp [path,same] at diff

lemma unit_peels : PositivePeels (Set.univ : Set (Unit → Bool)) 4 := by
  intro Z ne
  obtain ⟨x,hx⟩ := ne
  refine ⟨x,hx,?_⟩
  rintro ⟨y,_,move⟩
  obtain ⟨f,⟨_,yes⟩,no⟩ := (move false).nonempty
  cases x; cases y
  exact Bool.false_ne_true (no.symm.trans yes)

def Varies (H : Set (X → Bool)) := ∀ x, ∀ b, ∃ f ∈ H, f x = b

lemma plant_varies (hz : zeroRow _ ∈ J) (hv : Varies J) : Varies (plant I J) := by
  intro x b
  cases b
  · exact ⟨_,Or.inl rfl,rfl⟩
  rcases x with ⟨i,t,a⟩ | ⟨r,y⟩
  · refine ⟨path (place i a,true) (zeroRow _),Or.inr ⟨_,_,hz,rfl⟩,?_⟩
    cases t <;> cases a <;> simp [path,bit,mark,tag,ask,place]
  obtain ⟨g,hg,eq⟩ := hv y true
  exact ⟨path r g,Or.inr ⟨_,_,hg,rfl⟩,by simp [path,eq]⟩

lemma project_one {H : Set (X → Bool)} {e : Domain I Y ↪ X}
    (h : Shows H (plant I J) e) (hz : zeroRow _ ∈ J) (i : I) :
    Shows H J (enter e (none,false)) := by
  let r : Row I := (none,false)
  let p := key (I := I) none i
  have up := (h.child hz r p _ (hit _ _ _)).up
  refine ⟨?_,?_⟩
  · intro f hf
    rcases h.down _ hf with h0|⟨s,g,hg,eq⟩
    · have e0 : f ∘ enter e r = zeroRow _ :=
        funext fun y => congrFun h0 (.inr (r,y))
      exact e0.symm ▸ hz
    by_cases rs : r = s
    · subst s
      have eg : f ∘ enter e r = g :=
        funext fun y => (congrFun eq (.inr (r,y))).trans (by simp [path])
      exact eg.symm ▸ hg
    have e0 : f ∘ enter e r = zeroRow _ :=
      funext fun y => (congrFun eq (.inr (r,y))).trans (by simp [path,rs,zeroRow])
    exact e0.symm ▸ hz
  intro g hg
  obtain ⟨f,hf,eq⟩ := up g hg
  exact ⟨f,hf.1,eq⟩

theorem joint_examples (k : ℕ) : ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)),
    Thin H ∧ zeroRow _ ∈ H ∧ Varies H ∧ (∀ n ≤ k, Passes H n) ∧ PositivePeels H 4 := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,Set.univ,unit_thin,Set.mem_univ _,
      fun _ b => ⟨fun _ => b,Set.mem_univ _,rfl⟩,?_,unit_peels⟩
    intro n hn
    obtain rfl : n = 0 := by omega
    exact unit_passes
  | succ k ih =>
    obtain ⟨Y,inst,G,hg,hz,hv,hp,peel⟩ := ih
    let _ := inst
    refine ⟨Domain (Fin (k+1)) Y,inferInstance,plant _ G,plant_thin hg hz,
      Or.inl rfl,plant_varies hz hv,?_,plant_peels peel⟩
    intro n hn
    by_cases he : n = k+1
    · subst n; exact plant_passes hz (hp _ le_rfl)
    intro h
    exact hp n (by omega) (project_one h hz 0)

theorem separation (k : ℕ) : ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)),
    VCAtMost H 2 ∧ (∀ n ≤ k, Tests n H ∧ ForkTree n H) ∧ Compressible H 4 := by
  obtain ⟨X,inst,H,hv,_,_,hp,peel⟩ := joint_examples k
  let _ := inst
  exact ⟨X,inst,H,hv.vc,fun n hn =>
    ⟨Passes.self (hp n hn),(Passes.self (hp n hn)).forks⟩,peel.compress (by decide)⟩

#print axioms plant_peels
#print axioms separation

end SampleCompression.SeedResearch.Exchange.Block
