import SampleCompressionMeetCover

/-! Strict closure covers cannot be the general decomposition theorem:
the product of d singleton classes has VC dimension d but every
signed-intersection-closed subclass has at most 2^d rows. Ambient
superclasses avoid this particular obstruction. -/
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving

def oneHotRow {d n : ℕ} (a : Fin d → Fin n) (x : Fin d × Fin n) : Bool :=
  decide (x.2=a x.1)

def OneHotClass (d n : ℕ) : Set (Fin d × Fin n → Bool) :=
  Set.range (@oneHotRow d n)

theorem oneHot_vc (d n : ℕ) : VCAtMost (OneHotClass d n) d := by
  classical
  intro B hB
  obtain ⟨g,⟨a,rfl⟩,hfit⟩ := hB (fun _ => true)
  have hinj : Set.InjOn Prod.fst (↑B : Set (Fin d × Fin n)) := by
    intro x hx y hy he
    apply Prod.ext he
    have h1 : x.2=a x.1 := by simpa [oneHotRow] using hfit x hx
    have h2 : y.2=a y.1 := by simpa [oneHotRow] using hfit y hy
    exact h1.trans ((congrArg a he).trans h2.symm)
  have hc : (B.image Prod.fst).card≤d := by simpa using Finset.card_le_univ (B.image Prod.fst)
  rwa [Finset.card_image_of_injOn hinj] at hc

theorem oneHot_smallSupport (d n : ℕ) :
    OneHotClass d n ⊆ SmallSupport (Fin d × Fin n) d := by
  classical
  rintro g ⟨a,rfl⟩ B hB
  have hinj : Set.InjOn Prod.fst (↑B : Set (Fin d × Fin n)) := by
    intro x hx y hy he
    apply Prod.ext he
    have h1 : x.2=a x.1 := by simpa [oneHotRow] using hB x hx
    have h2 : y.2=a y.1 := by simpa [oneHotRow] using hB y hy
    exact h1.trans ((congrArg a he).trans h2.symm)
  have hc : (B.image Prod.fst).card≤d := by simpa using Finset.card_le_univ (B.image Prod.fst)
  rwa [Finset.card_image_of_injOn hinj] at hc

theorem oneHot_shatters (d n : ℕ) (hn : 2≤n) :
    let o : Fin n := ⟨0,by omega⟩
    let A := (Finset.univ : Finset (Fin d)).image (fun i => (i,o))
    A.card=d ∧ Shatters (OneHotClass d n) A := by
  classical
  dsimp only
  let o : Fin n := ⟨0,by omega⟩
  let t : Fin n := ⟨1,by omega⟩
  constructor
  · rw [Finset.card_image_of_injective _ (fun i j he => congrArg Prod.fst he),
      Finset.card_univ,Fintype.card_fin]
  · intro b
    let a (i : Fin d) := if b (i,o) then o else t
    refine ⟨oneHotRow a,⟨a,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change oneHotRow a (i,o)=b (i,o)
    have hne : o≠t := fun h => by have h' := congrArg Fin.val h; contradiction
    cases h : b (i,o) <;> simp [oneHotRow,a,h,hne]

/-- Two rows with the same selected sign in a block must choose the same
location, if their signed meet remains a one-hot row. -/
theorem oneHot_same_sign_location {d n : ℕ} {F : Set (Fin d × Fin n → Bool)}
    {b : Fin d × Fin n → Bool} (hsub : F⊆OneHotClass d n) (hc : SignedMeetClosed F b)
    {a c : Fin d → Fin n} (ha : oneHotRow a∈F) (hc' : oneHotRow c∈F)
    (i : Fin d) (hs : b (i,a i)=b (i,c i)) : a i=c i := by
  classical
  by_contra hne
  obtain ⟨w,hw⟩ := hsub (hc _ ha _ hc')
  have hval (j : Fin n) : oneHotRow w (i,j)=
      SignedMeet b (oneHotRow a) (oneHotRow c) (i,j) := congrFun hw _
  cases hA : b (i,a i)
  · have hC : b (i,c i)=false := hs.symm.trans hA
    have hwa : a i≠w i := by
      intro he
      have h := hval (a i)
      rw [he] at hA hne
      simp [oneHotRow,SignedMeet,hA,hne,he] at h
    have hwc : c i≠w i := by
      intro he
      have h := hval (c i)
      rw [he] at hC hne
      simp [oneHotRow,SignedMeet,hC,Ne.symm hne,he] at h
    have h := hval (w i)
    simp [oneHotRow,SignedMeet,Ne.symm hwa,Ne.symm hwc] at h
  · have hC : b (i,c i)=true := hs.symm.trans hA
    have ha' : a i=w i := by simpa [oneHotRow,SignedMeet,hA] using hval (a i)
    have hc'' : c i=w i := by simpa [oneHotRow,SignedMeet,hC] using hval (c i)
    exact hne (ha'.trans hc''.symm)

theorem oneHot_piece_card {d n : ℕ} {F : Set (Fin d × Fin n → Bool)}
    {b : Fin d × Fin n → Bool} (hsub : F⊆OneHotClass d n) (hc : SignedMeetClosed F b) :
    (by classical exact ((Finset.univ : Finset (Fin d → Fin n)).filter (fun a => oneHotRow a∈F)).card)≤2^d := by
  classical
  let A := (Finset.univ : Finset (Fin d → Fin n)).filter (fun a => oneHotRow a∈F)
  let code (a : Fin d → Fin n) : Fin d → Bool := fun i => b (i,a i)
  have hinj : Set.InjOn code (↑A : Set (Fin d → Fin n)) := by
    intro a ha c hc' he
    funext i
    exact oneHot_same_sign_location hsub hc (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hc').2 i (congrFun he i)
  have h := Finset.card_le_card_of_injOn code
    (s:=A) (t:=(Finset.univ : Finset (Fin d → Bool))) (fun _ _ => Finset.mem_univ _) hinj
  simpa using h

theorem strict_oneHot_cover_lower {d n m : ℕ} (F : Fin m → Set (Fin d × Fin n → Bool))
    (b : Fin m → Fin d × Fin n → Bool)
    (hsub : ∀ i,F i⊆OneHotClass d n)
    (hc : ∀ i,SignedMeetClosed (F i) (b i))
    (hcover : OneHotClass d n⊆⋃ i,F i) :
    n^d≤m*2^d := by
  classical
  let A (i : Fin m) := (Finset.univ : Finset (Fin d → Fin n)).filter (fun a => oneHotRow a∈F i)
  have hsub' : (Finset.univ : Finset (Fin d → Fin n))⊆Finset.univ.biUnion A := by
    intro a _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover ⟨a,rfl⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  calc
    n^d = (Finset.univ : Finset (Fin d → Fin n)).card := by simp
    _ ≤ (Finset.univ.biUnion A).card := Finset.card_le_card hsub'
    _ ≤ ∑ i,(A i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m,2^d := Finset.sum_le_sum (fun i _ => oneHot_piece_card (hsub i) (hc i))
    _ = _ := by simp

/-- Already at VC=1, no constant number of signed-intersection-closed
subclasses suffices for an exact cover. This is not an ambient-superclass
obstruction. -/
theorem strict_cover_unbounded_vc_one (M : ℕ) :
    let n := 2*M+2
    VCAtMost (OneHotClass 1 n) 1 ∧
    ¬ ∃ m : ℕ,m≤M ∧ ∃ (F : Fin m → Set (Fin 1 × Fin n → Bool))
      (b : Fin m → Fin 1 × Fin n → Bool),
      (∀ i,F i⊆OneHotClass 1 n) ∧ (∀ i,SignedMeetClosed (F i) (b i)) ∧
      OneHotClass 1 n⊆⋃ i,F i := by
  dsimp only
  refine ⟨oneHot_vc _ _,?_⟩
  rintro ⟨m,hm,F,b,hsub,hc,hcover⟩
  have hh := strict_oneHot_cover_lower F b hsub hc hcover
  norm_num at hh
  omega

theorem smallSupport_meetClosed (X : Type) (d : ℕ) : MeetClosed (SmallSupport X d) := by
  intro g hg f hf B hB
  apply hg B
  intro x hx
  have hh := hB x hx
  simp only [Bool.and_eq_true] at hh
  exact hh.1

theorem oneHot_ambient_zero_prior (d n : ℕ) :
    PriorSeedPool (OneHotClass d n) d 0 :=
  priorSeedPool_mono_class (oneHot_smallSupport d n)
    (priorSeedPool_of_compressible
      (meetClosed_compressible (smallSupport_meetClosed _ _) (smallSupport_vc d)))

#print axioms oneHot_shatters
#print axioms strict_oneHot_cover_lower
#print axioms strict_cover_unbounded_vc_one
#print axioms oneHot_ambient_zero_prior
end SampleCompression.SeedResearch
