import SampleCompressionMeetCover

/-! Even after choosing a baseline, the part of a sample disagreeing with
it can retain full VC dimension after any bounded number of observations. -/
namespace SampleCompression.SeedResearch.Grid
open scoped Classical
variable {d n r : ℕ}

abbrev Point (d n : ℕ) := Fin d × Fin n × Fin d
def block (x : Point d n) := (x.1,x.2.1)

def family (d n : ℕ) : Set (Point d n → Bool) :=
  {f | (∀ x y, f x = true → f y = true → block x = block y) ∨
    (∀ x y, f x = false → f y = false → x.1 = y.1 → x = y)}

lemma paired {A : Finset (Point d n)} (ha : Shatters (family d n) A)
    {x y : Point d n} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (hr : x.1 = y.1) :
    ∀ z ∈ A \ {x,y}, ∀ w ∈ A \ {x,y}, block z = block w := by
  obtain ⟨f,hf,hfit⟩ := ha (fun p => decide (p ∉ ({x,y} : Finset _)))
  have he : ∀ z ∈ A \ {x,y}, f z = true := by
    intro z hz
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hz
    exact (hfit z h).trans (decide_eq_true h')
  rcases hf with hp | hn
  · exact fun z hz w hw => hp z w (he _ hz) (he _ hw)
  exact (hne (hn x y (by simp [hfit x hx]) (by simp [hfit y hy]) hr)).elim

theorem vc (hd : 4 ≤ d) (n : ℕ) : VCAtMost (family d n) d := by
  intro A ha
  by_contra! h
  obtain ⟨x,hx,y,hy,hne,hr⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := A) (t := Finset.univ) (f := Prod.fst) (by simpa using h) (fun _ _ => Finset.mem_univ _)
  let D := A \ {x,y}
  have hD : 2 < D.card := by
    have hh := Finset.le_card_sdiff {x,y} A
    rw [Finset.card_pair hne] at hh
    exact lt_of_lt_of_le (by omega) hh
  obtain ⟨a,b,c,ha',hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hD
  have e := paired ha hx hy hne hr
  have e' := paired ha (Finset.mem_sdiff.mp ha').1 (Finset.mem_sdiff.mp hb).1 hab
    (Prod.mk.inj (e a ha' b hb)).1
  have cc : c ∈ A \ {a,b} := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hc).1,by simp [Ne.symm hac,Ne.symm hbc]⟩
  have all (z) (hz : z ∈ A) : block z = block c := by
    by_cases he : z ∈ ({a,b} : Finset _)
    · rcases Finset.mem_insert.mp he with rfl | hzb
      · exact e _ ha' _ hc
      rw [Finset.mem_singleton.mp hzb]
      exact e _ hb _ hc
    exact e' z (Finset.mem_sdiff.mpr ⟨hz,he⟩) c cc
  have hi : Set.InjOn (fun x => x.2.2) (↑A : Set (Point d n)) := by
    intro z hz w hw he
    have eq := Prod.mk.inj ((all z hz).trans (all w hw).symm)
    exact Prod.ext eq.1 (Prod.ext eq.2 he)
  rw [← Finset.card_image_of_injOn hi] at h
  exact h.not_ge (by simpa using Finset.card_le_univ (A.image (fun x => x.2.2)))

/-- In each copy there is either an all-true row or an all-false
transversal. The opposite constant target allows free changes on it. -/
def Free (b : Bool) (U : Finset (Point d n)) : Prop :=
  ∀ g : Point d n → Bool, (∀ x, x ∉ U → g x = b) → g ∈ family d n

lemma copy (f : Point d n → Bool) (i : Fin n) :
    ∃ b : Bool, ∃ U : Finset (Point d n), U.card = d ∧ Free b U ∧
      ∀ x ∈ U, x.2.1 = i ∧ f x ≠ b := by
  by_cases hh : ∃ j, ∀ k, f (j,i,k) = true
  · obtain ⟨j,hj⟩ := hh
    let e (k : Fin d) : Point d n := (j,i,k)
    have hi : Function.Injective e := fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2
    refine ⟨false,Finset.univ.image e,by simp [Finset.card_image_of_injective _ hi],?_,?_⟩
    · intro g hg
      have he (x) (hx : g x = true) : block x = (j,i) := by
        have hm : x ∈ Finset.univ.image e := by
          by_contra hn
          exact Bool.false_ne_true ((hg x hn).symm.trans hx)
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hm
        rfl
      exact Or.inl (fun x y hx hy => (he x hx).trans (he y hy).symm)
    intro x hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨rfl,by simp [e,hj]⟩
  push Not at hh
  choose c hc using hh
  let e (j : Fin d) : Point d n := (j,i,c j)
  have hi : Function.Injective e := fun _ _ h => (Prod.mk.inj h).1
  refine ⟨true,Finset.univ.image e,by simp [Finset.card_image_of_injective _ hi],?_,?_⟩
  · intro g hg
    have he (x) (hx : g x = false) : x = e x.1 := by
      have hm : x ∈ Finset.univ.image e := by
        by_contra hn
        exact Bool.false_ne_true (hx.symm.trans (hg x hn))
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hm
      rfl
    exact Or.inr (fun x y hx hy h => (he x hx).trans ((congrArg e h).trans (he y hy).symm))
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨rfl,hc j⟩

/-- The retained coordinates need not even be chosen from the
disagreement set. They may be arbitrary queries to the constant target. -/
theorem obstruction (d r : ℕ) (f : Point d (2*r+1) → Bool) :
    ∃ b : Bool, (fun _ => b) ∈ family d (2*r+1) ∧
      ∀ K : Finset (Point d (2*r+1)), K.card ≤ r →
        ∃ U : Finset (Point d (2*r+1)), U.card = d ∧
          (∀ x ∈ U, f x ≠ b ∧ x ∉ K) ∧ Free b U ∧
          Shatters {g | g ∈ family d (2*r+1) ∧ ∀ x ∈ K, g x = b} U := by
  choose c V hv hfree hp using copy f
  let I := (Finset.univ : Finset (Fin (2*r+1)))
  have many : ∃ b, r < (I.filter (fun i => c i = b)).card := by
    by_cases h : r < (I.filter (fun i => c i = true)).card
    · exact ⟨true,h⟩
    have he := Finset.card_filter_add_card_filter_not (s := I) (fun i => c i = true)
    have hn : I.card = 2*r+1 := by simp [I]
    have eq : I.filter (fun i => ¬ c i = true) = I.filter (fun i => c i = false) := by
      ext i
      cases e : c i <;> simp [e]
    rw [eq] at he
    exact ⟨false,by omega⟩
  obtain ⟨b,hb⟩ := many
  refine ⟨b,?_,?_⟩
  · cases b
    · exact Or.inl (by simp)
    exact Or.inr (by simp)
  intro K hk
  have hj : (K.image (fun x => x.2.1)).card < (I.filter (fun i => c i = b)).card :=
    lt_of_le_of_lt (Finset.card_image_le.trans hk) hb
  obtain ⟨i,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hj
  have ci := (Finset.mem_filter.mp hi).2
  have dis (x) (hx : x ∈ V i) (h : x ∈ K) : False :=
    hn (Finset.mem_image.mpr ⟨x,h,(hp i x hx).1⟩)
  refine ⟨V i,hv i,fun x hx => ⟨by rw [← ci]; exact (hp i x hx).2,dis x hx⟩,
    by rw [← ci]; exact hfree i,?_⟩
  intro l
  let g (x) := if x ∈ V i then l x else b
  exact ⟨g,⟨hfree i g (by intro x hx; simp [g,hx,ci]),
    fun x hx => by simp [g,show x ∉ V i from fun h => dis x h hx]⟩,
    fun x hx => by simp [g,hx]⟩

#print axioms vc
#print axioms obstruction

section
variable {X : Type*}

def marked (S : Sample X) (b : Bool) := S.filter (fun z => z.2 = b)

lemma mem_marked {S : Sample X} {x : X} {a b : Bool} :
    (x,a) ∈ marked S b ↔ (x,a) ∈ S ∧ a = b := Finset.mem_filter

noncomputable def sparseDecoder (U : Sample X) (x : X) : Bool :=
  if U.card = 1 ∧ marked U true = U then true
  else if U.Nonempty ∧ marked U false = U then decide ((x,false) ∉ U)
  else decide ((x,true) ∈ U)

lemma pure (S : Sample X) (b : Bool) : marked (marked S b) b = marked S b := by
  ext ⟨x,c⟩
  simp [mem_marked]

lemma opposite (S : Sample X) (b : Bool) : marked (marked S b) (!b) = ∅ := by
  ext ⟨x,c⟩
  cases b <;> cases c <;> simp [mem_marked]

theorem minority_compress {H : Set (X → Bool)} (hd : 2 ≤ d)
    (small : ∀ S, Realizable H S → ∃ b, (marked S b).card ≤ d) :
    Compressible H d := by
  have pick (S) (hs : Realizable H S) :
      ∃ U : Sample X, U ⊆ S ∧ U.card ≤ d ∧ Fits (sparseDecoder U) S := by
    have consistent (x : X) (ht : (x,true) ∈ S) (hf : (x,false) ∈ S) : False := by
      obtain ⟨_,_,hh⟩ := hs
      exact Bool.false_ne_true ((hh x false hf).symm.trans (hh x true ht))
    by_cases hp : (marked S true).Nonempty
    · obtain ⟨⟨x,b⟩,hx⟩ := hp
      obtain ⟨hx,rfl⟩ := mem_marked.mp hx
      by_cases hn : (marked S false).Nonempty
      · obtain ⟨⟨y,c⟩,hy⟩ := hn
        obtain ⟨hy,rfl⟩ := mem_marked.mp hy
        obtain ⟨b,hb⟩ := small S hs
        cases b with
        | false =>
          refine ⟨marked S false,Finset.filter_subset _ _,hb,?_⟩
          have ne := (show (marked S false).Nonempty from
            ⟨_,mem_marked.mpr ⟨hy,rfl⟩⟩)
          intro z t hz
          have e : marked (marked S false) true = ∅ := opposite S false
          cases t
          · simp [sparseDecoder,e,ne,ne.ne_empty.symm,pure,mem_marked,hz]
          · simp [sparseDecoder,e,ne,ne.ne_empty.symm,pure,mem_marked]
            exact consistent z hz
        | true =>
          by_cases ho : (marked S true).card = 1
          · let U := insert (y,false) (marked S true)
            have hc : U.card = 2 := by
              simp [U,Finset.card_insert_of_notMem (show (y,false) ∉ marked S true by
                simp [mem_marked]),ho]
            have hm : marked U false ≠ U := by
              intro he
              have ht : (x,true) ∈ U := Finset.mem_insert_of_mem (mem_marked.mpr ⟨hx,rfl⟩)
              exact Bool.false_ne_true (mem_marked.mp (he.symm ▸ ht :
                (x,true) ∈ marked U false)).2.symm
            refine ⟨U,Finset.insert_subset_iff.mpr ⟨hy,Finset.filter_subset _ _⟩,hc.le.trans hd,?_⟩
            intro z t hz
            simp only [sparseDecoder,hc,hm]
            cases t
            · simp [U,mem_marked,show (z,true) ∉ S from fun h => consistent z h hz]
            · simp [U,mem_marked,hz]
          refine ⟨marked S true,Finset.filter_subset _ _,hb,?_⟩
          have ne : (marked S true).Nonempty := ⟨_,mem_marked.mpr ⟨hx,rfl⟩⟩
          have e : marked (marked S true) false = ∅ := opposite S true
          intro z t hz
          cases t
          · simp [sparseDecoder,ho,e,ne.ne_empty.symm,mem_marked,
              show (z,true) ∉ S from fun h => consistent z h hz]
          · simp [sparseDecoder,ho,e,ne.ne_empty.symm,mem_marked,hz]
      refine ⟨{(x,true)},Finset.singleton_subset_iff.mpr hx,by simp; omega,?_⟩
      intro z t hz
      cases t
      · exact (hn ⟨_,mem_marked.mpr ⟨hz,rfl⟩⟩).elim
      simp [sparseDecoder,marked]
    refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    intro z t hz
    cases t
    · simp [sparseDecoder]
    exact (hp ⟨_,mem_marked.mpr ⟨hz,rfl⟩⟩).elim
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else ∅,
    sparseDecoder,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)
end

theorem compress (hd : 2 ≤ d) (n : ℕ) : Compressible (family d n) d := by
  apply minority_compress hd
  rintro S ⟨f,hf,hfit⟩
  rcases hf with hp | hn
  · have hi : Set.InjOn (fun p => p.1.2.2) (↑(marked S true) : Set (Point d n × Bool)) := by
      rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
      obtain ⟨hx,rfl⟩ := mem_marked.mp hx
      obtain ⟨hy,rfl⟩ := mem_marked.mp hy
      have eq := Prod.mk.inj (hp x y (hfit _ _ hx) (hfit _ _ hy))
      exact Prod.ext (Prod.ext eq.1 (Prod.ext eq.2 he)) rfl
    refine ⟨true,?_⟩
    rw [← Finset.card_image_of_injOn hi]
    simpa using Finset.card_le_univ ((marked S true).image (fun p => p.1.2.2))
  have hi : Set.InjOn (fun p => p.1.1) (↑(marked S false) : Set (Point d n × Bool)) := by
    rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
    obtain ⟨hx,rfl⟩ := mem_marked.mp hx
    obtain ⟨hy,rfl⟩ := mem_marked.mp hy
    exact Prod.ext (hn x y (hfit _ _ hx) (hfit _ _ hy) he) rfl
  refine ⟨false,?_⟩
  rw [← Finset.card_image_of_injOn hi]
  simpa using Finset.card_le_univ ((marked S false).image (fun p => p.1.1))

#print axioms minority_compress
#print axioms compress

end SampleCompression.SeedResearch.Grid
