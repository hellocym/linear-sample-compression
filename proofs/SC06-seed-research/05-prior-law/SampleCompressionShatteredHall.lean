import SampleCompressionCombinatorial
import SampleCompressionUpstreamAdapter
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Indicators of arbitrary partial samples admit a local shattered-set
spanning family. Independent indicators can be matched simultaneously
to distinct *unlabelled* shattered subsets of the given domains. -/
namespace SampleCompression.SeedResearch.ShatteredHall
open SampleCompression.Combinatorial
open scoped Classical
universe u v
variable {X : Type u} {H : Set (X → Bool)} {ι : Type v}

noncomputable def pattern (H : Set (X → Bool)) (U : Finset X) (b : X → Bool) :
    ↥H → ℚ :=
  fun g => if ∀ x ∈ U, g.val x = b x then 1 else 0

noncomputable def monoRow (H : Set (X → Bool)) (U : Finset X) : ↥H → ℚ :=
  pattern H U (fun _ => true)

noncomputable def indicator (H : Set (X → Bool)) (S : Sample X) : ↥H → ℚ :=
  fun g => if Fits g.val S then 1 else 0

noncomputable def dom (S : Sample X) : Finset X := S.image Prod.fst

noncomputable def choices (H : Set (X → Bool)) (S : Sample X) : Finset (Finset X) :=
  (dom S).powerset.filter (Shatters H)

/-- Adjacent patterns sum to the indicator with the flipped coordinate omitted. -/
lemma flip_sum {U : Finset X} {x : X} {a b : X → Bool}
    (hx : x ∈ U) (hne : a x ≠ b x) (he : ∀ y ∈ U.erase x, a y = b y) :
    pattern H U a + pattern H U b = pattern H (U.erase x) a := by
  funext g
  have split (c : X → Bool) :
      (∀ y ∈ U, g.val y = c y) ↔
        g.val x = c x ∧ ∀ y ∈ U.erase x, g.val y = c y := by
    have hh := Finset.forall_mem_insert (a := x) (s := U.erase x)
      (p := fun y => g.val y = c y)
    rwa [Finset.insert_erase hx] at hh
  have eq : (∀ y ∈ U.erase x, g.val y = b y) ↔ ∀ y ∈ U.erase x, g.val y = a y :=
    forall_congr' fun y => forall_congr' fun hy => by rw [he y hy]
  simp only [Pi.add_apply,pattern,split,eq]
  cases h1 : a x <;> cases h2 : b x <;> cases h3 : g.val x <;>
    simp [h1,h2] at hne ⊢

/-- Propagate from a single pattern by changing its coordinates one at a time. -/
lemma propagate {U : Finset X} {V : Submodule ℚ (↥H → ℚ)} {a : X → Bool}
    (ha : pattern H U a ∈ V)
    (hsub : ∀ T ⊂ U, ∀ c, pattern H T c ∈ V) (b : X → Bool) :
    pattern H U b ∈ V := by
  suffices h : ∀ D : Finset X, D ⊆ U → ∀ c : X → Bool,
      (∀ x ∈ U, x ∉ D → c x = a x) → pattern H U c ∈ V from
    h U Finset.Subset.rfl b (fun _ hx hn => (hn hx).elim)
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ c hc
    have eq : pattern H U c = pattern H U a := by
      funext g
      have e : (∀ x ∈ U, g.val x = c x) ↔ ∀ x ∈ U, g.val x = a x :=
        forall_congr' fun x => forall_congr' fun hx => by rw [hc x hx (by simp)]
      simp only [pattern,e]
    rwa [eq]
  | @insert x D _ ih =>
    intro hd c hc
    obtain ⟨hx,hs⟩ := Finset.insert_subset_iff.mp hd
    by_cases h : c x = a x
    · apply ih hs
      intro y hy hn
      by_cases e : y = x
      · exact e.symm ▸ h
      exact hc y hy (by simp [e,hn])
    let q := Function.update c x (a x)
    have hq : pattern H U q ∈ V := by
      apply ih hs
      intro y hy hn
      by_cases e : y = x
      · simp [q,e]
      rw [show q y = c y from Function.update_of_ne e _ _]
      exact hc y hy (by simp [e,hn])
    have hh : pattern H U c + pattern H U q ∈ V := by
      rw [flip_sum hx (show c x ≠ q x by simpa [q] using h)
        (fun y hy => (Function.update_of_ne (Finset.mem_erase.mp hy).1 _ _).symm)]
      exact hsub _ (Finset.erase_ssubset hx) c
    simpa using V.sub_mem hh hq

theorem local_span {V : Submodule ℚ (↥H → ℚ)} (U : Finset X)
    (hv : ∀ T ⊆ U, Shatters H T → monoRow H T ∈ V) (b : X → Bool) :
    pattern H U b ∈ V := by
  induction U using Finset.strongInductionOn generalizing b with
  | _ U ih =>
    have sub (T : Finset X) (ht : T ⊂ U) (c : X → Bool) : pattern H T c ∈ V :=
      ih T ht (fun A h => hv A (h.trans ht.1)) c
    by_cases h : Shatters H U
    · exact propagate (a := fun _ => true) (hv _ Finset.Subset.rfl h) sub b
    unfold Shatters at h
    push Not at h
    obtain ⟨a,ha⟩ := h
    have zero : pattern H U a = 0 := by
      funext g
      obtain ⟨x,hx,hne⟩ := ha g.val g.property
      exact ite_eq_right (show ¬ ∀ y ∈ U, g.val y = a y from fun hh => hne (hh x hx))
    exact propagate (a := a) (by rw [zero]; exact V.zero_mem) sub b

theorem indicator_span {S : Sample X} (hr : Realizable H S)
    {V : Submodule ℚ (↥H → ℚ)} (hv : ∀ A ∈ choices H S, monoRow H A ∈ V) :
    indicator H S ∈ V := by
  obtain ⟨f,_,hf⟩ := hr
  have eq : indicator H S = pattern H (dom S) f := by
    funext g
    have e : Fits g.val S ↔ ∀ x ∈ dom S, g.val x = f x := by
      constructor
      · intro h x hx
        obtain ⟨⟨z,b⟩,hz,rfl⟩ := Finset.mem_image.mp hx
        exact (h _ _ hz).trans (hf _ _ hz).symm
      intro h x b hx
      exact (h x (Finset.mem_image.mpr ⟨(x,b),hx,rfl⟩)).trans (hf x b hx)
    simp only [indicator,pattern,e]
  rw [eq]
  apply local_span
  exact fun A h hs => hv _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h,hs⟩)

theorem rank_bound (S : ι → Sample X) (hr : ∀ i, Realizable H (S i))
    (s : Finset ι) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i : ↥s => indicator H (S i.val))) ≤
      (s.biUnion fun i => choices H (S i)).card := by
  let B := s.biUnion fun i => choices H (S i)
  let u (A : ↥B) := monoRow H A.val
  have hs : Submodule.span ℚ (Set.range fun i : ↥s => indicator H (S i.val)) ≤
      Submodule.span ℚ (Set.range u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply indicator_span (hr i.val)
    intro A hA
    have ha : A ∈ B := Finset.mem_biUnion.mpr ⟨_,i.property,hA⟩
    exact Submodule.subset_span ⟨⟨A,ha⟩,rfl⟩
  have := Module.Finite.span_of_finite ℚ (Set.finite_range u)
  exact (Submodule.finrank_mono hs).trans
    ((finrank_range_le_card (R := ℚ) u).trans_eq (Fintype.card_coe B))

/-- Hall's condition for every subfamily follows from local spanning. -/
theorem assign_independent [Finite ι] (S : ι → Sample X) (hr : ∀ i, Realizable H (S i))
    (hi : LinearIndependent ℚ (fun i => indicator H (S i))) :
    ∃ A : ι → Finset X, Function.Injective A ∧ ∀ i, A i ⊆ dom (S i) ∧ Shatters H (A i) := by
  have hall (s : Finset ι) : s.card ≤ (s.biUnion fun i => choices H (S i)).card := by
    have h := rank_bound S hr s
    have h' : LinearIndependent ℚ (fun i : ↥s => indicator H (S i.val)) :=
      hi.comp Subtype.val Subtype.val_injective
    rwa [finrank_span_eq_card h',Fintype.card_coe] at h
  obtain ⟨A,hinj,ha⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i => choices H (S i))).mp hall
  refine ⟨A,hinj,fun i => ?_⟩
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (ha i)
  exact ⟨Finset.mem_powerset.mp h1,h2⟩

/-- An ordering in which each sample has a realization outside all earlier
cylinders already suffices. Conflicts everywhere are unnecessary. -/
theorem independent_ordered [Fintype ι] (S : ι → Sample X) (w : ι → ℕ)
    (hg : ∀ i, ∃ g ∈ H, Fits g (S i) ∧ ∀ j, Fits g (S j) → j ≠ i → w i < w j) :
    LinearIndependent ℚ (fun i => indicator H (S i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hn
  let F := Finset.univ.filter fun j => c j ≠ 0
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image F w
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  obtain ⟨g,hg',hf,ho⟩ := hg j
  let x : ↥H := ⟨g,hg'⟩
  have he := congrFun hc x
  rw [Finset.sum_apply,Finset.sum_eq_single j] at he
  · have hz : c j = 0 := by simpa [x,indicator,hf] using he
    exact (Finset.mem_filter.mp hj).2 hz
  · intro k hk hne
    by_cases h : c k = 0
    · simp [h]
    have hbad : ¬ Fits g (S k) := fun hfit =>
      (ho _ hfit hne).not_ge (hmax k (Finset.mem_filter.mpr ⟨hk,h⟩))
    simp [x,indicator,hbad]
  · simp

theorem assign_conflicts [Finite ι] (S : ι → Sample X) (hr : ∀ i, Realizable H (S i))
    (hcl : ∀ i j, i ≠ j → ¬ Compatible (S i) (S j)) :
    ∃ A : ι → Finset X, Function.Injective A ∧ ∀ i, A i ⊆ dom (S i) ∧ Shatters H (A i) := by
  let _ := Fintype.ofFinite ι
  apply assign_independent S hr
  apply independent_ordered S (fun _ => 0)
  intro i
  obtain ⟨g,hg,hf⟩ := hr i
  refine ⟨g,hg,hf,?_⟩
  intro j hj hne
  exact (hcl i j hne.symm (fun x a b ha hb => (hf x a ha).symm.trans (hj x b hb))).elim

#print axioms assign_independent
#print axioms assign_conflicts

/-- The SC01 clique obstruction cannot rule out budget d, on any domain. -/
theorem no_clique_obstruction {d : ℕ} (hd : VCAtMost H d) (F : Finset (Sample X))
    (hr : ∀ S ∈ F, Realizable H S)
    (hcl : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → ¬ Compatible S T) :
    F.card ≤ keyCapacity F d := by
  obtain ⟨A,hi,ha⟩ := assign_conflicts (fun i : ↥F => i.val) (fun i => hr _ i.property)
    (fun i j he => hcl _ i.property _ j.property (fun e => he (Subtype.ext e)))
  let B := F.biUnion fun S => allowedKeys S d
  have sub : Finset.univ.image A ⊆ B.image dom := by
    intro a he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨g,_,hg⟩ := hr _ i.property
    let K := (A i).image (fun x => (x,g x))
    have hk : K ⊆ i.val := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨z,b⟩,hz,rfl⟩ := Finset.mem_image.mp ((ha i).1 hx)
      change (z,g z) ∈ i.val
      rwa [hg z b hz]
    have hc := (show K.card ≤ d from Finset.card_image_le.trans (hd _ (ha i).2))
    refine Finset.mem_image.mpr ⟨K,Finset.mem_biUnion.mpr ⟨_,i.property,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hk,hc⟩⟩,?_⟩
    simp [dom,K,Finset.image_image,Function.comp_def]
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at h

/-- Every nonempty subfamily has a realization hitting at least one
and at most L records. Only the current subfamily matters. -/
def Peelable (H : Set (X → Bool)) (S : ι → Sample X) (L : ℕ) : Prop :=
  ∀ I : Finset ι, I.Nonempty → ∃ g ∈ H, (I.filter fun i => Fits g (S i)).Nonempty ∧
    (I.filter fun i => Fits g (S i)).card ≤ L

theorem peel_subfamily {S : ι → Sample X} {L : ℕ} (h : Peelable H S L) (I : Finset ι) :
    ∃ J ⊆ I, I.card ≤ J.card * L ∧ ∃ w : ι → ℕ,
      ∀ i ∈ J, ∃ g ∈ H, Fits g (S i) ∧ ∀ j ∈ J, Fits g (S j) → j ≠ i → w i < w j := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases he : I.Nonempty
    · obtain ⟨g,hg,⟨i,hi⟩,hc⟩ := h I he
      let D := I.filter fun j => Fits g (S j)
      have hi' : i ∈ D := hi
      have hs : I \ D ⊂ I :=
        ⟨Finset.sdiff_subset,fun hf => (Finset.mem_sdiff.mp
          (hf (Finset.mem_filter.mp hi).1)).2 hi'⟩
      obtain ⟨J,hj,hsize,w,hw⟩ := ih _ hs
      have hn : i ∉ J := fun hh => (Finset.mem_sdiff.mp (hj hh)).2 hi'
      let M := J.sup w + 1
      refine ⟨insert i J,Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_filter.mp hi).1,hj.trans Finset.sdiff_subset⟩,?_,Function.update w i M,?_⟩
      · have eq : (I \ D).card + D.card = I.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        rw [Finset.card_insert_of_notMem hn,Nat.add_mul,Nat.one_mul,← eq]
        exact Nat.add_le_add hsize hc
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · refine ⟨g,hg,(Finset.mem_filter.mp hi).2,?_⟩
        intro j hh hf hne
        have ha := Finset.mem_sdiff.mp (hj ((Finset.mem_insert.mp hh).resolve_left hne))
        exact (ha.2 (Finset.mem_filter.mpr ⟨ha.1,hf⟩)).elim
      obtain ⟨f,hf,hfit,hw'⟩ := hw k hk
      refine ⟨f,hf,hfit,?_⟩
      intro j hh hfj hne
      rw [Function.update_of_ne (show k ≠ i from fun e => hn (e ▸ hk))]
      by_cases e : j = i
      · rw [e,Function.update_self]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := w) hk)
      rw [Function.update_of_ne e]
      exact hw' _ ((Finset.mem_insert.mp hh).resolve_left e) hfj hne
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅,Finset.Subset.rfl,by simp,fun _ => 0,by simp⟩

theorem peel_capacity {S : ι → Sample X} {L : ℕ} (h : Peelable H S L) (I : Finset ι) :
    I.card ≤ (I.biUnion fun i => choices H (S i)).card * L := by
  obtain ⟨J,hj,hc,w,hw⟩ := peel_subfamily h I
  have hi := independent_ordered (H := H) (fun i : ↥J => S i.val) (fun i => w i.val)
    (fun i => by
      obtain ⟨g,hg,hf,ho⟩ := hw _ i.property
      exact ⟨g,hg,hf,fun j hfit hne =>
        ho _ j.property hfit (fun e => hne (Subtype.ext e))⟩)
  obtain ⟨A,hinj,ha⟩ := assign_independent _ (fun i => by
    obtain ⟨g,hg,hf,_⟩ := hw _ i.property
    exact ⟨g,hg,hf⟩) hi
  apply hc.trans
  apply Nat.mul_le_mul_right
  have hs : Finset.univ.image A ⊆ I.biUnion fun i => choices H (S i) := by
    intro a he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_biUnion.mpr ⟨_,hj j.property,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (ha j).1,(ha j).2⟩⟩
  have hh := Finset.card_le_card hs
  rwa [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_coe] at hh

#print axioms no_clique_obstruction
#print axioms peel_capacity

theorem assign_peelable [Finite ι] {S : ι → Sample X} {L : ℕ} (h : Peelable H S L) :
    ∃ a : ι → Finset X × Fin L, Function.Injective a ∧
      ∀ i, (a i).1 ⊆ dom (S i) ∧ Shatters H (a i).1 := by
  let F (i : ι) := (choices H (S i)).product (Finset.univ : Finset (Fin L))
  have hall (I : Finset ι) : I.card ≤ (I.biUnion F).card := by
    have he : I.biUnion F = (I.biUnion fun i => choices H (S i)).product
        (Finset.univ : Finset (Fin L)) := by
      ext p
      simp [F]
    rw [he,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact peel_capacity h I
  obtain ⟨a,hi,ha⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  refine ⟨a,hi,fun i => ?_⟩
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (Finset.mem_product.mp (ha i)).1
  exact ⟨Finset.mem_powerset.mp h1,h2⟩

/-- The template labels certify key availability. They need not be
the labels of the original sample or the output of its decoder. -/
def Covers (H : Set (X → Bool)) (T : ι → Sample X) (g : ι → X → Bool) : Prop :=
  ∀ S, Realizable H S → ∃ i, dom (T i) ⊆ dom S ∧ Fits (g i) S

open SampleCompression.SideInformation

theorem peel_side [Finite ι] {R : Set (X → Bool)} {d b : ℕ}
    {T : ι → Sample X} {g : ι → X → Bool}
    (hd : VCAtMost R d) (h : Peelable R T (2^b)) (hc : Covers H T g) :
    SideCompressible H d b := by
  obtain ⟨a,hi,ha⟩ := assign_peelable h
  let out (p : Finset X × Fin (2^b)) : X → Bool :=
    if hp : ∃ i, a i = p then g (Classical.choose hp) else fun _ => false
  let dec (p : Sample X × Fin (2^b)) := out (dom p.1,p.2)
  have pick (S : Sample X) (hs : Realizable H S) :
      ∃ p : Sample X × Fin (2^b), p.1 ⊆ S ∧ p.1.card ≤ d ∧ Fits (dec p) S := by
    obtain ⟨i,ht,hfit⟩ := hc S hs
    let K := (a i).1.image (fun x => (x,g i x))
    have hk : K ⊆ S := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨z,c⟩,hz,rfl⟩ := Finset.mem_image.mp (ht ((ha i).1 hx))
      change (z,g i z) ∈ S
      rwa [hfit z c hz]
    have he : dom K = (a i).1 := by simp [dom,K,Finset.image_image,Function.comp_def]
    refine ⟨(K,(a i).2),hk,Finset.card_image_le.trans (hd _ (ha i).2),?_⟩
    have hi' : ∃ j, a j = a i := ⟨i,rfl⟩
    change Fits (out (dom K,(a i).2)) S
    rw [he,Prod.mk.eta]
    unfold out
    rw [dite_eq_left hi',hi (Classical.choose_spec hi')]
    exact hfit
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else (∅,0),
    dec,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

theorem peel_compress [Finite ι] {R : Set (X → Bool)} {d b : ℕ}
    {T : ι → Sample X} {g : ι → X → Bool}
    (hd : VCAtMost R d) (h : Peelable R T (2^b)) (hc : Covers H T g) :
    Compressible H (9*d+3*b+3) :=
  eliminate_all FiniteTransport.bit_elimination (peel_side hd h hc)

theorem peel_one [Finite ι] {R : Set (X → Bool)} {d : ℕ}
    {T : ι → Sample X} {g : ι → X → Bool}
    (hd : VCAtMost R d) (h : Peelable R T 1) (hc : Covers H T g) :
    Compressible H d := by
  obtain ⟨enc,dec,hok⟩ := peel_side (b := 0) hd h hc
  refine ⟨fun S => (enc S).1,fun K => dec (K,0),?_⟩
  intro S hs
  obtain ⟨hs1,hs2,hf⟩ := hok S hs
  refine ⟨hs1,hs2,?_⟩
  have he : (enc S).2 = 0 := Fin.ext (Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (show (enc S).2.val < 1 from (enc S).2.isLt)))
  rw [← he]
  exact hf

#print axioms peel_side
#print axioms peel_one
#print axioms peel_compress

end SampleCompression.SeedResearch.ShatteredHall
