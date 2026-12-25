import SampleCompressionCertifiedBlocks

/-! SC06-E: an obstruction to exact disjoint error-block certificates.
Stars of a complete graph have VC dimension at most two, but every short
certificate leaves a second star sharing an error with a selected star.
This refutes the universal compressed-block premise, not weak trace pools. -/
namespace SampleCompression.SeedResearch
universe u
variable {V : Type u} [DecidableEq V]

def graphStar (v : V) (x : V × V) : Bool := decide (x.1 = v ∨ x.2 = v)
def StarClass (V : Type u) [DecidableEq V] : Set (V × V → Bool) :=
  {g | g = (fun _ => false) ∨ ∃ v : V, g = graphStar v}

lemma graphStar_true {v : V} {x : V × V} : graphStar v x = true ↔ x.1 = v ∨ x.2 = v := by
  simp [graphStar]

theorem starClass_vc_two : VCAtMost (StarClass V) 2 := by
  classical
  intro A hA
  by_contra hn
  have hthree : 3 ≤ A.card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hrest : 2 ≤ (A.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    omega
  obtain ⟨B,hB,hBc⟩ := Finset.exists_subset_card_eq hrest
  obtain ⟨q,z,hqz,hBq⟩ := Finset.card_eq_two.mp hBc
  have hq : q ∈ A.erase p := hB (by rw [hBq]; simp)
  have hz : z ∈ A.erase p := hB (by rw [hBq]; simp)
  obtain ⟨hqp,hqA⟩ := Finset.mem_erase.mp hq
  obtain ⟨hzp,hzA⟩ := Finset.mem_erase.mp hz
  let lab (b : Bool × Bool) (x : V × V) : Bool :=
    if x=p then true else if x=q then b.1 else if x=z then b.2 else false
  choose f hf hfit using fun b => hA (lab b)
  have hfp (b : Bool × Bool) : f b p = true := by simpa [lab] using hfit b p hp
  have hfq (b : Bool × Bool) : f b q = b.1 := by simpa [lab,hqp] using hfit b q hqA
  have hfz (b : Bool × Bool) : f b z = b.2 := by simpa [lab,hzp,hqz.symm] using hfit b z hzA
  have hmem (b : Bool × Bool) : f b ∈ ({graphStar p.1,graphStar p.2} : Finset (V × V → Bool)) := by
    rcases hf b with h | ⟨v,h⟩
    · have hh := hfp b
      rw [h] at hh
      contradiction
    · have hh := hfp b
      rw [h,graphStar_true] at hh
      rcases hh with hh | hh
      · subst v
        simp [h]
      · subst v
        simp [h]
  have hinj : Function.Injective f := by
    intro a b he
    apply Prod.ext
    · exact (hfq a).symm.trans ((congrArg (fun g => g q) he).trans (hfq b))
    · exact (hfz a).symm.trans ((congrArg (fun g => g z) he).trans (hfz b))
  have hc : (Finset.univ : Finset (Bool×Bool)).card ≤
      ({graphStar p.1,graphStar p.2} : Finset (V×V → Bool)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro b _
      exact hmem b
    · exact hinj.injOn
  have hfour : (Finset.univ : Finset (Bool×Bool)).card = 4 := by decide
  have htwo : ({graphStar p.1,graphStar p.2} : Finset (V×V → Bool)).card ≤ 2 := by
    calc
      _ ≤ ({graphStar p.2} : Finset (V×V → Bool)).card+1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  omega

noncomputable def negativeSample (V : Type u) [Fintype V] : Sample (V × V) :=
  by classical exact Finset.univ.map ⟨fun x => (x,false),fun _ _ h => congrArg Prod.fst h⟩

omit [DecidableEq V] in
lemma negativeSample_mem [Fintype V] {p : (V×V)×Bool} :
    p ∈ negativeSample V ↔ p.2 = false := by
  classical
  constructor
  · intro hp
    obtain ⟨x,_,h⟩ := Finset.mem_map.mp hp
    exact (congrArg Prod.snd h).symm
  · intro hp
    exact Finset.mem_map.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl hp.symm⟩

noncomputable def touchedVertices (U : Sample (V×V)) : Finset V :=
  by classical exact (U.image fun p => p.1.1) ∪ (U.image fun p => p.1.2)

lemma touched_card (U : Sample (V×V)) : (touchedVertices U).card ≤ 2*U.card := by
  classical
  unfold touchedVertices
  exact (Finset.card_union_le _ _).trans (by
    have h1 := Finset.card_image_le (s := U) (f := fun p => p.1.1)
    have h2 := Finset.card_image_le (s := U) (f := fun p => p.1.2)
    omega)

lemma star_avoids_untouched [Fintype V] {U : Sample (V×V)} {v : V}
    (hU : U ⊆ negativeSample V) (hv : v ∉ touchedVertices U) :
    Fits (graphStar v) U := by
  classical
  intro x y hp
  have hy := negativeSample_mem.mp (hU hp)
  have hx1 : x.1 ≠ v := by
    intro he
    apply hv
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),hp,he⟩)
  have hx2 : x.2 ≠ v := by
    intro he
    apply hv
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),hp,he⟩)
  change y = false at hy
  rw [hy]
  simp [graphStar,hx1,hx2]

lemma fresh_vertex [Fintype V] (U : Sample (V×V)) (v : V)
    (hcard : 2*U.card+1 < Fintype.card V) :
    ∃ w : V, w ∉ touchedVertices U ∧ w ≠ v := by
  classical
  let A := insert v (touchedVertices U)
  have hA : A.card < Fintype.card V := by
    have hh := Finset.card_insert_le v (touchedVertices U)
    have hh' := touched_card U
    dsimp [A]
    omega
  by_contra hn
  push Not at hn
  have hsub : (Finset.univ : Finset V) ⊆ A := by
    intro w _
    by_cases he : w=v
    · exact Finset.mem_insert.mpr (Or.inl he)
    · have hw : w ∈ touchedVertices U := by by_contra hnot; exact he (hn w hnot)
      exact Finset.mem_insert.mpr (Or.inr hw)
  have hh := Finset.card_le_card hsub
  rw [Finset.card_univ] at hh
  omega

/-- No uniformly short exact block certificate can work even at VC dimension
two. The initial seed is allowed to depend on the complete sample. -/
theorem certified_star_obstruction (r : ℕ) :
    let V := Fin (4*r+2)
    let S := negativeSample V
    ∀ K0 : Sample (V×V), K0 ⊆ S → K0.card ≤ r →
      ¬ UniformErrorBlocks (StarClass V) S K0 r := by
  classical
  dsimp only
  intro K0 hK0 hK0c hblocks
  obtain ⟨g,hg,hgFit,T,hTc,hcert⟩ := hblocks K0 Finset.Subset.rfl hK0
  let U := K0 ∪ T
  have hUS : U ⊆ negativeSample (Fin (4*r+2)) := Finset.union_subset hK0 hcert.1
  have hUc : U.card ≤ 2*r := (Finset.card_union_le _ _).trans (by omega)
  have hcard : 2*U.card+1 < Fintype.card (Fin (4*r+2)) := by
    rw [Fintype.card_fin]
    omega
  rcases hg with he | ⟨v,he⟩
  · obtain ⟨w,hw,_⟩ := fresh_vertex U (0 : Fin (4*r+2)) hcard
    have hfit := star_avoids_untouched hUS hw
    have hfit0 : Fits (graphStar w) K0 := fun x y hp => hfit x y (Finset.mem_union_left _ hp)
    have hfitT : Fits (graphStar w) T := fun x y hp => hfit x y (Finset.mem_union_right _ hp)
    have hgT : Fits g T := by intro x y hp; rw [he]; exact (negativeSample_mem.mp (hcert.1 hp)).symm
    have ht1 : correctPoints (graphStar w) T = T :=
      Finset.filter_eq_self.mpr fun p hp => hfitT p.1 p.2 hp
    have ht2 : correctPoints g T = T :=
      Finset.filter_eq_self.mpr fun p hp => hgT p.1 p.2 hp
    have hd := hcert.2.1 (graphStar w) (Or.inr ⟨w,rfl⟩) hfit0 (ht1.trans ht2.symm)
    let p : ((Fin (4*r+2))×(Fin (4*r+2)))×Bool := ((w,w),false)
    have hp : p ∈ negativeSample (Fin (4*r+2)) := negativeSample_mem.mpr rfl
    have hpd : p ∈ deviations (graphStar w) (negativeSample (Fin (4*r+2))) :=
      Finset.mem_filter.mpr ⟨hp,by simp [p,graphStar]⟩
    rw [hd] at hpd
    have hbad := (Finset.mem_filter.mp hpd).2
    simp [he,p] at hbad
  · obtain ⟨w,hw,hne⟩ := fresh_vertex U v hcard
    have hfit := star_avoids_untouched hUS hw
    have hf0 : Fits (graphStar w) K0 := fun x y hp => hfit x y (Finset.mem_union_left _ hp)
    have hfT : Fits (graphStar w) T := fun x y hp => hfit x y (Finset.mem_union_right _ hp)
    have hdis := hcert.2.2 (graphStar w) (Or.inr ⟨w,rfl⟩) hf0 hfT
    let p : ((Fin (4*r+2))×(Fin (4*r+2)))×Bool := ((v,w),false)
    have hp : p ∈ negativeSample (Fin (4*r+2)) := negativeSample_mem.mpr rfl
    have hgD : p ∈ deviations g (negativeSample (Fin (4*r+2))) :=
      Finset.mem_filter.mpr ⟨hp,by simp [p,he,graphStar]⟩
    have hfD : p ∈ deviations (graphStar w) (negativeSample (Fin (4*r+2))) :=
      Finset.mem_filter.mpr ⟨hp,by simp [p,graphStar]⟩
    exact Finset.disjoint_left.mp hdis hgD hfD

theorem not_finite_uniform_certified_blocks : ¬ FiniteUniformCertifiedBlocks.{0} := by
  classical
  rintro ⟨A,hA⟩
  let r := A*2
  let V := Fin (4*r+2)
  let X := V×V
  let S := negativeSample V
  have hS : Realizable (StarClass V) S :=
    ⟨fun _ => false,Or.inl rfl,fun x y hp => (negativeSample_mem.mp hp).symm⟩
  obtain ⟨K0,hK0,hK0c,hcert⟩ :=
    hA X (inferInstance : Finite X) (StarClass V) 2 (by decide) starClass_vc_two S hS
  exact certified_star_obstruction r K0 hK0 hK0c hcert

#print axioms starClass_vc_two
#print axioms certified_star_obstruction
#print axioms not_finite_uniform_certified_blocks
end SampleCompression.SeedResearch

