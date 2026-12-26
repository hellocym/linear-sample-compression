import SampleCompressionSupportGap

/-! A priority on labeled k-subsets. Every obstruction to such
a priority is closed under every deletion and both new labels. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {k : ℕ} {T S : Sample X}
variable {F : Finset (Sample X)}

def Fresh (T : Sample X) (x : X) := ∀ b, (x,b) ∉ T

noncomputable def swapIn (T : Sample X) (p : X × Bool) (x : X) (b : Bool) :=
  insert (x,b) (T.erase p)

def Legal (H : Set (X → Bool)) (k : ℕ) (T : Sample X) :=
  Realizable H T ∧ T.card = k

def Move (H : Set (X → Bool)) (F : Finset (Sample X)) (T : Sample X) (x : X) :=
  Fresh T x ∧ ∀ b, Realizable H (insert (x,b) T) ∧ ∀ p ∈ T, swapIn T p x b ∈ F

structure Core (H : Set (X → Bool)) (k : ℕ) (F : Finset (Sample X)) : Prop where
  nonempty : F.Nonempty
  legal : ∀ T ∈ F, Legal H k T
  move : ∀ T ∈ F, ∃ x, Move H F T x

def Priority (H : Set (X → Bool)) (F : Finset (Sample X)) (s : Sample X → ℕ) :=
  ∀ T ∈ F, ∀ x, Move H F T x → ∃ b, ∃ p ∈ T, s T < s (swapIn T p x b)

lemma peel (hn : ∀ A, ¬ Core H k A) (hl : ∀ T ∈ F, Legal H k T) :
    ∃ s, Priority H F s := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F.Nonempty
    · have hbad : ¬ ∀ T ∈ F, ∃ x, Move H F T x :=
        fun he => hn F ⟨h,hl,he⟩
      push Not at hbad
      obtain ⟨U,hu,stop⟩ := hbad
      obtain ⟨s,hs⟩ := ih (F.erase U) (Finset.erase_ssubset hu)
        (fun T ht => hl T (Finset.mem_of_mem_erase ht))
      let m := F.sup s + 1
      let v (T) := if T = U then m else s T
      refine ⟨v,fun T ht x hx => ?_⟩
      have tu : T ≠ U := by rintro rfl; exact stop x hx
      by_cases hit : ∃ b, ∃ p ∈ T, swapIn T p x b = U
      · obtain ⟨b,p,hp,eq⟩ := hit
        refine ⟨b,p,hp,?_⟩
        simp only [v,eq,tu,ite_false,ite_true]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := s) ht)
      push Not at hit
      have he : Move H (F.erase U) T x :=
        ⟨hx.1,fun b => ⟨(hx.2 b).1,fun p hp =>
          Finset.mem_erase.mpr ⟨hit b p hp,(hx.2 b).2 p hp⟩⟩⟩
      obtain ⟨b,p,hp,lt⟩ := hs T (Finset.mem_erase.mpr ⟨tu,ht⟩) x he
      exact ⟨b,p,hp,by simpa only [v,ite_eq_right tu,ite_eq_right (hit b p hp)] using lt⟩
    exact ⟨fun _ => 0,fun T ht => (h ⟨T,ht⟩).elim⟩

noncomputable def layer [Fintype X] (H : Set (X → Bool)) (k : ℕ) :=
  Finset.univ.filter (Legal H k)

@[simp] lemma mem_layer [Fintype X] : T ∈ layer H k ↔ Legal H k T := by simp [layer]

theorem priority_iff [Fintype X] :
    (∃ s, Priority H (layer H k) s) ↔ ∀ A, ¬ Core H k A := by
  refine ⟨?_,fun hn => peel hn (fun _ h => mem_layer.mp h)⟩
  rintro ⟨s,hs⟩ A ha
  obtain ⟨T,ht,hm⟩ := Finset.exists_max_image _ s ha.nonempty
  obtain ⟨x,hx⟩ := ha.move _ ht
  have he : Move H (layer H k) T x :=
    ⟨hx.1,fun b => ⟨(hx.2 b).1,fun p hp =>
      mem_layer.mpr (ha.legal _ ((hx.2 b).2 p hp))⟩⟩
  obtain ⟨b,p,hp,lt⟩ := hs _ (mem_layer.mpr (ha.legal _ ht)) _ he
  exact lt.not_ge (hm _ ((hx.2 b).2 p hp))

#print axioms priority_iff

def Best (s : Sample X → ℕ) (T S : Sample X) :=
  T ⊆ S ∧ ∀ U ⊆ S, U.card = T.card → s U ≤ s T

lemma below (h : Realizable H S) (sub : T ⊆ S) : Realizable H T := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun _ _ hx => he _ _ (sub hx)⟩

lemma swap_sub {p : X × Bool} {x : X} {b : Bool} (ht : T ⊆ S) (hx : (x,b) ∈ S) :
    swapIn T p x b ⊆ S := Finset.insert_subset hx ((Finset.erase_subset _ _).trans ht)

lemma swap_card {x : X} (hx : Fresh T x) (b : Bool) {p : X × Bool} (hp : p ∈ T) :
    (swapIn T p x b).card = T.card := by
  rw [swapIn,Finset.card_insert_of_notMem (fun h => hx b (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one hp]

lemma agree [Fintype X] {s : Sample X → ℕ} (hs : Priority H (layer H k) s)
    (ht : Legal H k T) {x : X}
    (h : ∀ b, ∃ S, Realizable H S ∧ Best s T S ∧ (x,b) ∈ S) : False := by
  choose A ha hm hy using h
  have hx : Fresh T x := by
    intro b hb
    obtain ⟨f,_,fit⟩ := ha (!b)
    have hh := (fit x b ((hm (!b)).1 hb)).symm.trans (fit x _ (hy (!b)))
    cases b <;> contradiction
  have mv : Move H (layer H k) T x := by
    refine ⟨hx,fun b => ⟨below (ha b) (Finset.insert_subset (hy b) (hm b).1),?_⟩⟩
    intro p hp
    exact mem_layer.mpr ⟨below (ha b) (swap_sub (hm b).1 (hy b)),
      (swap_card hx b hp).trans ht.2⟩
  obtain ⟨b,p,hp,lt⟩ := hs T (mem_layer.mpr ht) x mv
  exact lt.not_ge ((hm b).2 _ (swap_sub (hm b).1 (hy b)) (swap_card hx b hp))

theorem compress [Fintype X] (hn : ∀ A, ¬ Core H k A) : Compressible H k := by
  obtain ⟨s,hs⟩ := priority_iff.mpr hn
  let out (T : Sample X) (x : X) : Bool :=
    if T.card < k then decide ((x,true) ∈ T)
    else decide (∃ S, Realizable H S ∧ Best s T S ∧ (x,true) ∈ S)
  have pick (S) (hr : Realizable H S) :
      ∃ T ⊆ S, T.card ≤ k ∧ Fits (out T) S := by
    by_cases small : S.card < k
    · refine ⟨S,Finset.Subset.refl _,small.le,?_⟩
      intro x b hx
      simp only [out,ite_eq_left small]
      cases b with
      | true => exact decide_eq_true hx
      | false =>
        obtain ⟨f,_,hf⟩ := hr
        exact decide_eq_false (fun ht => Bool.false_ne_true
          ((hf _ _ hx).symm.trans (hf _ _ ht)))
    obtain ⟨T,ht,hm⟩ := Finset.exists_max_image _ s
      (Finset.powersetCard_nonempty.mpr (le_of_not_gt small))
    obtain ⟨sub,hc⟩ := Finset.mem_powersetCard.mp ht
    have hb : Best s T S := ⟨sub,fun U hu eq =>
      hm U (Finset.mem_powersetCard.mpr ⟨hu,eq.trans hc⟩)⟩
    refine ⟨T,sub,hc.le,fun x b hx => ?_⟩
    simp only [out,ite_eq_right (not_lt.mpr hc.ge)]
    cases b with
    | true => exact decide_eq_true ⟨S,hr,hb,hx⟩
    | false =>
      apply decide_eq_false
      intro he
      apply agree (x := x) hs ⟨below hr sub,hc⟩
      intro b
      cases b
      · exact ⟨S,hr,hb,hx⟩
      exact he
  refine ⟨fun S => if h : Realizable H S then Classical.choose (pick S h) else ∅,out,?_⟩
  intro S hr
  simpa only [dite_eq_left hr] using Classical.choose_spec (pick S hr)

#print axioms compress

end SampleCompression.SeedResearch.Exchange
