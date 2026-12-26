import SampleCompressionCombinatorial

/-! A recursive one-coordinate rule can have unbounded cost already at
VC dimension two, even with a two-point ordinary compression scheme. -/
namespace SampleCompression.SeedResearch.PivotDepth
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {G : Set (Y → Bool)} {k : ℕ}

/-- Try a point x with charged label b. If that labelled point occurs,
retain it and recurse in its slice. Otherwise delete x at zero cost,
without imposing any constraint on H since x may be absent. -/
def Budget (H : Set (X → Bool)) (D : Finset X) : ℕ → Prop
  | 0 => ∀ x ∈ D, ∀ f ∈ H, ∀ g ∈ H, f x = g x
  | k+1 => ∀ E ⊆ D, E.Nonempty → ∃ x ∈ E, ∃ b : Bool,
      Budget {f | f ∈ H ∧ f x = b} (E.erase x) k

/-- Heredity under projection, taking a subclass and relabelling inputs. -/
theorem transfer {D : Finset X} {F : Finset Y} (e : Y ↪ X)
    (hd : ∀ y ∈ F, e y ∈ D)
    (hg : ∀ g ∈ G, ∃ f ∈ H, ∀ y, f (e y) = g y)
    (hb : Budget H D k) : Budget G F k := by
  induction k generalizing H G D F with
  | zero =>
    rw [Budget] at hb ⊢
    intro y hy a ha b hbb
    obtain ⟨f,hf,he⟩ := hg a ha
    obtain ⟨g,hg',he'⟩ := hg b hbb
    exact (he y).symm.trans ((hb _ (hd _ hy) _ hf _ hg').trans (he' y))
  | succ k ih =>
    rw [Budget] at hb ⊢
    intro E he hn
    obtain ⟨x,hx,b,hb'⟩ := hb (E.image e) (by
      intro p hp
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hp
      exact hd y (he hy)) (hn.image e)
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨z,hz,b,ih ?_ ?_ hb'⟩
    · intro y hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_erase.mpr ⟨fun h => hne (e.injective h),Finset.mem_image_of_mem e hy⟩
    rintro g ⟨hg',gb⟩
    obtain ⟨f,hf,hfg⟩ := hg g hg'
    exact ⟨f,⟨hf,(hfg z).trans gb⟩,hfg⟩

abbrev Color := Bool × Bool
abbrev Point (X : Type) := Color × X

def branch (i : Color) (f : X → Bool) (z : Point X) : Bool :=
  if z.1 = i then f z.2 else i.1

def fork (H : Set (X → Bool)) : Set (Point X → Bool) :=
  {g | ∃ i f, f ∈ H ∧ g = branch i f}

def Constants (H : Set (X → Bool)) : Prop := ∀ b : Bool, (fun _ => b) ∈ H

theorem constants (h : Constants H) : Constants (fork H) := by
  intro b
  exact ⟨(b,false),_,h b,by funext x; simp [branch]⟩

def emb (i : Color) : X ↪ Point X := ⟨fun x => (i,x),fun _ _ he => (Prod.mk.inj he).2⟩

theorem fork_hard [Fintype X] [Nonempty X] (h : ¬ Budget H Finset.univ k) :
    ¬ Budget (fork H) Finset.univ (k+1) := by
  intro hb
  rw [Budget] at hb
  obtain ⟨x,_,b,hc⟩ := hb Finset.univ Finset.Subset.rfl Finset.univ_nonempty
  let i : Color := (b,!x.1.2)
  have ne : x.1 ≠ i := by
    intro he
    have hh : x.1.2 = !x.1.2 := (Prod.mk.inj he).2
    cases h' : x.1.2 <;> simp [h'] at hh
  apply h
  apply transfer (emb i) _ _ hc
  · intro y _
    have dis : emb i y ≠ x := fun he => ne (congrArg Prod.fst he.symm)
    simpa only [@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b))] using
      And.intro dis (Finset.mem_univ (emb i y))
  intro g hg
  refine ⟨branch i g,⟨⟨i,g,hg,rfl⟩,?_⟩,?_⟩
  · exact (ite_eq_right ne : branch i g x = i.1)
  intro y
  change branch i g (i,y) = g y
  simp [branch]

lemma inside (hc : Constants H) (i : Color) {g : Point X → Bool} (hg : g ∈ fork H) :
    (fun x => g (i,x)) ∈ H := by
  obtain ⟨j,f,hf,rfl⟩ := hg
  by_cases he : i = j
  · simpa [branch,he] using hf
  simpa [branch,he] using hc j.1

/-- Two different children forbid any third shattered point. -/
lemma split_small {A : Finset (Point X)} (ha : Shatters (fork H) A)
    {x y : Point X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x.1 ≠ y.1) :
    ∀ z ∈ A, z = x ∨ z = y := by
  intro z hz
  by_contra! hn
  have test {a b c : Point X} (aa : a ∈ A) (ab : b ∈ A) (ac : c ∈ A)
      (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b ≠ c) : False := by
    obtain ⟨_,⟨j,g,_,rfl⟩,hf⟩ := ha (fun p => if p = a then a.1.1 else !a.1.1)
    have h1 := hf _ aa
    have h2 := hf _ ab
    have h3 := hf _ ac
    have ba : b ≠ a := fun h => hab (congrArg Prod.fst h.symm)
    have ca : c ≠ a := fun h => hac (congrArg Prod.fst h.symm)
    by_cases e : a.1 = j
    · simp [branch,ba,← e,hab.symm] at h2
    have bc : b.1 ≠ c.1 := by
      intro eq
      obtain ⟨_,⟨l,f,_,rfl⟩,hk⟩ := ha (fun p => if p = b then true else if p = c then false else !b.1.1)
      have ha' := hk _ aa
      have hb' := hk _ ab
      have hc' := hk _ ac
      by_cases e' : b.1 = l
      · simp [branch,← e',hab,Ne.symm ba,Ne.symm ca] at ha'
      simp [branch,← eq,e',hbc.symm] at hb' hc'
      exact Bool.false_ne_true (hc'.symm.trans hb')
    by_cases e' : b.1 = j
    · have ce : c.1 ≠ j := by rw [← e']; exact bc.symm
      simp [branch,ce,ca] at h3
      simp [branch,e] at h1
      exact (Bool.not_eq_self _).mp (h3.symm.trans h1)
    simp [branch,e',ba] at h2
    simp [branch,e] at h1
    exact (Bool.not_eq_self _).mp (h2.symm.trans h1)
  by_cases he : x.1 = z.1
  · exact test hy hx hz hxy.symm (he ▸ hxy.symm) hn.1.symm
  exact test hx hy hz hxy he hn.2.symm

theorem fork_vc (hc : Constants H) (hv : VCAtMost H 2) :
    VCAtMost (fork H) 2 := by
  intro A ha
  by_cases he : A.Nonempty
  · obtain ⟨x,hx⟩ := he
    by_cases h : ∀ y ∈ A, x.1 = y.1
    · have hi : Set.InjOn Prod.snd (↑A : Set (Point X)) := fun y hy z hz e =>
        Prod.ext ((h _ hy).symm.trans (h _ hz)) e
      rw [← Finset.card_image_of_injOn hi]
      apply hv
      intro b
      obtain ⟨g,hg,hf⟩ := ha (fun y => b y.2)
      refine ⟨_,inside hc x.1 hg,?_⟩
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      rw [h z hz]
      exact hf z hz
    push Not at h
    obtain ⟨y,hy,hne⟩ := h
    have sub : A ⊆ {x,y} := fun z hz => by simpa using split_small ha hx hy hne z hz
    exact (Finset.card_le_card sub).trans (Finset.card_le_two)
  simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- A symmetric decoder using two (possibly equal) equally labelled points. -/
def PairCode (H : Set (X → Bool)) : Prop :=
  ∃ D : X → X → Bool → X → Bool, (∀ x y b, D x y b = D y x b) ∧
    ∀ g ∈ H, ∀ P : X → Prop, (∃ x, P x) → ∃ x y, P x ∧ P y ∧ g x = g y ∧
      ∀ z, P z → D x y (g x) z = g z

theorem fork_code (hc : Constants H) (h : PairCode H) : PairCode (fork H) := by
  obtain ⟨D,hs,hd⟩ := h
  let out (x y : Point X) (b : Bool) :=
    if x.1 = y.1 then branch x.1 (D x.2 y.2 b) else fun _ => b
  refine ⟨out,?_,?_⟩
  · intro x y b
    by_cases e : x.1 = y.1
    · simp [out,e,hs x.2 y.2]
    simp [out,e,Ne.symm e]
  intro g hg P hn
  have localPair (i : Color) (hi : ∃ x, P (i,x))
      (he : ∀ z, P z → z.1 ≠ i → g z = i.1) :
      ∃ x y, P x ∧ P y ∧ g x = g y ∧ ∀ z, P z → out x y (g x) z = g z := by
    obtain ⟨x,y,hx,hy,heq,hf⟩ := hd _ (inside hc i hg) (fun x => P (i,x)) hi
    refine ⟨(i,x),(i,y),hx,hy,heq,?_⟩
    rintro ⟨j,z⟩ hz
    by_cases e : j = i
    · subst j
      simpa [out,branch] using hf z hz
    simp [out,branch,e,he (j,z) hz e]
  obtain ⟨i,f,hf,rfl⟩ := hg
  by_cases hi : ∃ x, P (i,x)
  · exact localPair i hi (fun z _ e => by simp [branch,e])
  have c (z : Point X) (hz : P z) : branch i f z = i.1 := by
    have ne : z.1 ≠ i := fun e => hi ⟨z.2,by rw [← e]; exact hz⟩
    simp [branch,ne]
  obtain ⟨⟨j,x⟩,hx⟩ := hn
  by_cases he : ∃ y, P y ∧ j ≠ y.1
  · obtain ⟨y,hy,hne⟩ := he
    refine ⟨(j,x),y,hx,hy,(c _ hx).trans (c _ hy).symm,?_⟩
    intro z hz
    simp [out,hne,c _ hx,c _ hz]
  exact localPair j ⟨x,hx⟩ (fun z hz ne => (he ⟨z,hz,ne.symm⟩).elim)

theorem pair_compress (h : PairCode H) : Compressible H 2 := by
  obtain ⟨D,hs,hd⟩ := h
  let rep (K : Sample X) (p : X × X × Bool) := K = {(p.1,p.2.2),(p.2.1,p.2.2)}
  let out (K : Sample X) := if hp : ∃ p, rep K p then
      let p := Classical.choose hp
      D p.1 p.2.1 p.2.2
    else fun _ => false
  have recover (x y : X) (b : Bool) : out {(x,b),(y,b)} = D x y b := by
    let K : Sample X := {(x,b),(y,b)}
    have hp : ∃ p, rep K p := ⟨(x,y,b),rfl⟩
    change out K = _
    simp only [out,dite_eq_left hp]
    have uniq (p) (h : rep K p) : D p.1 p.2.1 p.2.2 = D x y b := by
      rcases p with ⟨a,c,t⟩
      change ({(x,b),(y,b)} : Sample X) = {(a,t),(c,t)} at h
      have hit (z : X × Bool) := Finset.ext_iff.mp h z
      have ha := hit (a,t)
      have hc := hit (c,t)
      have hx := hit (x,b)
      have hy := hit (y,b)
      simp at ha hc hx hy
      change D a c t = _
      rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases hc with ⟨e,_⟩ | ⟨e,_⟩ <;> subst_vars <;> first | rfl | exact hs _ _ _ | simp_all
    exact uniq _ (Classical.choose_spec hp)
  have pick (S) (hr : Realizable H S) :
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 2 ∧ Fits (out K) S := by
    obtain ⟨g,hg,hf⟩ := hr
    by_cases he : S.Nonempty
    · obtain ⟨⟨u,b⟩,hu⟩ := he
      obtain ⟨x,y,hx,hy,hxy,fit⟩ := hd g hg (fun z => (z,g z) ∈ S)
        ⟨u,by rwa [hf u b hu]⟩
      refine ⟨{(x,g x),(y,g x)},Finset.insert_subset_iff.mpr
        ⟨hx,Finset.singleton_subset_iff.mpr (by rwa [hxy])⟩,Finset.card_le_two,?_⟩
      rw [recover]
      intro z c hz
      have eq := hf z c hz
      exact (fit z (by rwa [eq])).trans eq
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅,Finset.Subset.rfl,by simp,by simp [Fits]⟩
  refine ⟨fun S => if hh : Realizable H S then Classical.choose (pick S hh) else ∅,out,?_⟩
  intro S hh
  simpa only [dite_eq_left hh] using Classical.choose_spec (pick S hh)

theorem unbounded (k : ℕ) : ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X)
    (H : Set (X → Bool)), Constants H ∧ VCAtMost H 2 ∧ PairCode H ∧
      Compressible H 2 ∧ ¬ Budget H Finset.univ k := by
  induction k with
  | zero =>
    let H := (Set.univ : Set (Unit → Bool))
    have hc : PairCode H := by
      refine ⟨fun _ _ b _ => b,fun _ _ _ => rfl,?_⟩
      rintro g _ P ⟨x,hx⟩
      exact ⟨x,x,hx,hx,rfl,fun y _ => congrArg g (Subsingleton.elim _ _)⟩
    refine ⟨Unit,inferInstance,inferInstance,H,fun _ => Set.mem_univ _,?_,hc,
      pair_compress hc,?_⟩
    · intro A _
      exact (Finset.card_le_univ A).trans (by simp)
    intro hb
    rw [Budget] at hb
    exact Bool.false_ne_true (hb () (Finset.mem_univ _) (fun _ => false)
      (Set.mem_univ _) (fun _ => true) (Set.mem_univ _))
  | succ k ih =>
    obtain ⟨X,hx,hn,H,hc,hv,hp,_,hb⟩ := ih
    have h := fork_code hc hp
    exact ⟨Point X,inferInstance,inferInstance,fork H,constants hc,
      fork_vc hc hv,h,pair_compress h,fork_hard hb⟩

#print axioms fork_vc
#print axioms fork_hard
#print axioms pair_compress
#print axioms unbounded

def Partial (H : Set (X → Bool)) (D : Finset X) (k : ℕ) : Prop :=
  ∃ dec : Sample X → X → Bool, ∀ S, Realizable H S → (∀ z ∈ S, z.1 ∈ D) →
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ k ∧ Fits (dec K) S

lemma partial_empty (H : Set (X → Bool)) (k : ℕ) : Partial H ∅ k := by
  refine ⟨fun _ _ => false,fun S _ hs =>
    ⟨∅,Finset.empty_subset _,by simp,fun x b hx => ?_⟩⟩
  exact (Finset.notMem_empty _ (hs (x,b) hx)).elim

theorem combine {D : Finset X} (x : X) (b : Bool)
    (h0 : Partial H (D.erase x) (k+1))
    (h1 : Partial {f | f ∈ H ∧ f x = b} (D.erase x) k) :
    Partial H D (k+1) := by
  obtain ⟨d0,h0⟩ := h0
  obtain ⟨d1,h1⟩ := h1
  let out (U : Sample X) (y : X) :=
    if (x,b) ∈ U then if y = x then b else d1 (U.erase (x,b)) y
    else if y = x then !b else d0 U y
  refine ⟨out,?_⟩
  rintro S ⟨g,hg,hf⟩ hd
  let R := S.filter fun p => p.1 ≠ x
  have mem (z : X × Bool) : z ∈ R ↔ z ∈ S ∧ z.1 ≠ x := Finset.mem_filter
  have hr (z) (hz : z ∈ R) : z.1 ∈ D.erase x :=
    Finset.mem_erase.mpr ⟨((mem _).mp hz).2,hd z ((mem _).mp hz).1⟩
  have fit : Fits g R := fun y c hy => hf y c ((mem _).mp hy).1
  by_cases hx : (x,b) ∈ S
  · obtain ⟨K,hk,hc,he⟩ := h1 R ⟨g,⟨hg,hf x b hx⟩,fit⟩ hr
    have hn : (x,b) ∉ K := fun h => ((mem _).mp (hk h)).2 rfl
    refine ⟨insert (x,b) K,Finset.insert_subset_iff.mpr
      ⟨hx,hk.trans (Finset.filter_subset _ _)⟩,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc),?_⟩
    intro y c hy
    by_cases e : y = x
    · subst y
      simpa [out] using (hf x b hx).symm.trans (hf x c hy)
    simpa [out,e,Finset.erase_insert hn] using he y c ((mem _).mpr ⟨hy,e⟩)
  obtain ⟨K,hk,hc,he⟩ := h0 R ⟨g,hg,fit⟩ hr
  have sub := hk.trans (Finset.filter_subset _ _)
  have hn : (x,b) ∉ K := fun h => hx (sub h)
  refine ⟨K,sub,hc,?_⟩
  intro y c hy
  by_cases e : y = x
  · subst y
    have ne : c ≠ b := fun eq => hx (eq ▸ hy)
    cases b <;> cases c <;> simp_all only [out,ite_eq_right hn,ite_true,ne_eq,
      Bool.not_true,Bool.not_false]
  simpa [out,e,hn] using he y c ((mem _).mpr ⟨hy,e⟩)

theorem partial_of_budget {D : Finset X} (hb : Budget H D k) : Partial H D k := by
  induction k generalizing D H with
  | zero =>
    rw [Budget] at hb
    by_cases hh : H.Nonempty
    · obtain ⟨g,hg⟩ := hh
      refine ⟨fun _ => g,?_⟩
      rintro S ⟨f,hf,hfit⟩ hd
      exact ⟨∅,Finset.empty_subset _,by simp,fun x b hx =>
        (hb x (hd (x,b) hx) g hg f hf).trans (hfit _ _ hx)⟩
    refine ⟨fun _ _ => false,?_⟩
    rintro _ ⟨f,hf,_⟩
    exact (hh ⟨f,hf⟩).elim
  | succ k ih =>
    induction D using Finset.strongInductionOn with
    | _ D ihD =>
      by_cases hn : D.Nonempty
      · rw [Budget] at hb
        obtain ⟨x,hx,b,hb'⟩ := hb _ Finset.Subset.rfl hn
        apply combine x b _ (ih hb')
        apply ihD _ (Finset.erase_ssubset hx)
        rw [Budget]
        exact fun E he => hb E (he.trans (Finset.erase_subset _ _))
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact partial_empty _ _

theorem budget_compress [Fintype X] (hb : Budget H Finset.univ k) : Compressible H k := by
  obtain ⟨dec,hd⟩ := partial_of_budget hb
  have pick (S) (hs : Realizable H S) := hd S hs (fun _ _ => Finset.mem_univ _)
  refine ⟨fun S => if hh : Realizable H S then Classical.choose (pick S hh) else ∅,dec,?_⟩
  intro S hh
  simpa only [dite_eq_left hh] using Classical.choose_spec (pick S hh)

#print axioms budget_compress

end SampleCompression.SeedResearch.PivotDepth
