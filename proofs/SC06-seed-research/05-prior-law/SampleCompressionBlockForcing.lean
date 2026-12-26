import SampleCompressionHiddenBlock

/-! An independent shattering argument for matrices whose entries have
the form F_i(C ∪ D). No monotonicity of F_i is needed. -/
namespace SampleCompression.SeedResearch.HiddenBlock
open scoped Classical
variable {I X : Type} [Fintype I]
variable (R : I → I → Prop) (F : I → Finset I → Bool)

def Changes (i : I) (S : Finset I) : Prop := i ∉ S ∧ F i S ≠ F i (insert i S)

def Critical (i : I) (S : Finset I) : Prop :=
  Changes F i S ∧ ∀ j, j ≠ i → j ∉ S → F i (insert j S) = F i (insert i (insert j S))

omit [Fintype I] in
lemma toggle {i j : I} {S : Finset I} (hs : Critical F i S) (hj : j ∉ S) :
    ∃ C, S ⊆ C ∧ j ∉ C ∧ F i C ≠ F i (insert j C) := by
  by_cases h : F i S ≠ F i (insert j S)
  · exact ⟨S,Finset.Subset.rfl,hj,h⟩
  have hn : j ≠ i := by
    rintro rfl
    exact h hs.1.2
  refine ⟨insert i S,Finset.subset_insert _ _,by simp [hn,hj],?_⟩
  rw [Finset.insert_comm,← hs.2 j hn hj,← not_ne_iff.mp h]
  exact hs.1.2.symm

lemma critical (i : I) (h : F i ∅ ≠ F i {i}) : ∃ S, Critical F i S := by
  let A := Finset.univ.filter (Changes F i)
  have hn : A.Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.notMem_empty _,by simpa using h⟩⟩
  obtain ⟨S,hs,hmax⟩ := Finset.exists_max_image A Finset.card hn
  have hc := (Finset.mem_filter.mp hs).2
  refine ⟨S,hc,fun j hn hj => ?_⟩
  by_contra he
  have hm := hmax (insert j S) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by simp [Ne.symm hn,hc.1],he⟩)
  rw [Finset.card_insert_of_notMem hj] at hm
  omega

omit [Fintype I] in
lemma critical_edge
    (hq : ∀ i j, j ≠ i → ¬ R i j → ∀ S, F i (insert j S) = F i S)
    {i j : I} {S : Finset I} (hs : Critical F i S) (hj : j ∉ S) :
    i = j ∨ R i j := by
  by_contra! hn
  obtain ⟨C,_,_,hc⟩ := toggle F hs hj
  exact hc (hq i j hn.1.symm hn.2 C).symm

def Covers (S : I → Finset I) (U E : Finset I) : Prop :=
  ∀ j ∈ U, ∃ i ∈ E, j ∉ S i

omit [Fintype I] in
lemma private_points (S : I → Finset I) (hs : ∀ i, i ∉ S i) (U : Finset I) :
    ∃ E ⊆ U, Covers S U E ∧
      ∀ i ∈ E, ∃ j ∈ U, j ∉ S i ∧ ∀ l ∈ E, l ≠ i → j ∈ S l := by
  let A := U.powerset.filter (Covers S U)
  have hn : A.Nonempty := ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    Finset.Subset.rfl,fun j hj => ⟨j,hj,hs j⟩⟩⟩
  obtain ⟨E,he,hm⟩ := Finset.exists_min_image A Finset.card hn
  obtain ⟨hu,hc⟩ := Finset.mem_filter.mp he
  have sub := Finset.mem_powerset.mp hu
  refine ⟨E,sub,hc,fun i hi => ?_⟩
  have h : ¬ Covers S U (E.erase i) := by
    intro hh
    have hle := hm (E.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset _ _).trans sub),hh⟩)
    exact (Finset.card_erase_lt_of_mem hi).not_ge hle
  unfold Covers at h
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hp (l) (hl : l ∈ E) (hne : l ≠ i) := hj' l (Finset.mem_erase.mpr ⟨hne,hl⟩)
  obtain ⟨l,hl,hl'⟩ := hc j hj
  have eq : l = i := by_contra fun e => hl' (hp l hl e)
  exact ⟨j,hj,eq ▸ hl',hp⟩

#print axioms critical
#print axioms private_points

/-- There are no requirements on the completed values of F except
that its i-th bit can change and invisible coordinates have no effect. -/
theorem matrix_budget {H : Set (X → Bool)} {d : ℕ}
    (hd : VCAtMost H d)
    (hc : ∀ i, F i ∅ ≠ F i {i})
    (hq : ∀ i j, j ≠ i → ¬ R i j → ∀ S, F i (insert j S) = F i S)
    (p : I → Finset I → X) (tag : X → I) (ht : ∀ i C, tag (p i C) = i)
    (h : ∀ D, ∃ g ∈ H, ∀ i C, g (p i C) = F i (C ∪ D)) :
    Budget R d := by
  choose S hs using fun i => critical F i (hc i)
  intro U
  obtain ⟨E,he,hcov,hpriv⟩ := private_points S (fun i => (hs i).1.1) U
  refine ⟨E,he,?_,?_⟩
  · choose v _ hv hm using fun i : ↥E => hpriv i i.property
    choose C sub _ flip using fun i : ↥E => toggle F (hs i.val) (hv i)
    have other (i j : ↥E) (ne : i ≠ j) : v j ∈ C i := sub i
      (hm j i i.property (fun e => ne (Subtype.ext e)))
    let x (i : ↥E) := p i.val (C i)
    have hi : Function.Injective x := by
      intro i j eq
      apply Subtype.ext
      exact (ht _ _).symm.trans ((congrArg tag eq).trans (ht _ _))
    have sh : Shatters H (Finset.univ.image x) := by
      intro b
      let A := Finset.univ.filter fun i => F i.val (C i) ≠ b (x i)
      let D := A.image v
      obtain ⟨g,hg,hh⟩ := h D
      refine ⟨g,hg,?_⟩
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      change g (p i.val (C i)) = _
      rw [hh]
      by_cases e : F i.val (C i) = b (x i)
      · have ds : D ⊆ C i := by
          intro u hu
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
          exact other i j (by rintro rfl; exact (Finset.mem_filter.mp hj).2 e)
        rw [Finset.union_eq_left.mpr ds]
        exact e
      have hvd : v i ∈ D := Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩
      have eq : C i ∪ D = insert (v i) (C i) := by
        apply Finset.Subset.antisymm
        · intro u hu
          rcases Finset.mem_union.mp hu with hx|hx
          · exact Finset.mem_insert_of_mem hx
          obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
          by_cases hne : i = j
          · subst j
            exact Finset.mem_insert_self _ _
          exact Finset.mem_insert_of_mem (other i j hne)
        exact Finset.insert_subset (Finset.mem_union_right _ hvd) Finset.subset_union_left
      rw [eq]
      have uniq (a b c : Bool) (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
        cases a <;> cases b <;> cases c <;> simp_all only [ne_eq,not_true_eq_false]
      exact uniq _ _ _ (flip i) e
    have hh := hd _ sh
    rwa [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at hh
  intro j hj
  obtain ⟨i,hi,hj⟩ := hcov j hj
  exact ⟨i,hi,critical_edge R F hq (hs i) hj⟩

#print axioms matrix_budget

end SampleCompression.SeedResearch.HiddenBlock
