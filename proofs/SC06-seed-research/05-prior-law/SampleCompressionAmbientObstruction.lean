import SampleCompressionStrictMeetObstruction

/-! A hereditary obstruction to ambient signed-meet covers. The domain
consists of small subsets of the row index set. Its VC dimension is
logarithmic in the allowed subset size, but a large piece of rows forces
a large star for every choice of signs. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

/-- A top-centered star in a meet-closed class forces shattering. -/
theorem topStar_shatters {G : Set (X → Bool)} (hc : MeetClosed G)
    (A : Finset X) (htop : ∃ g∈G, ∀ x∈A,g x=true)
    (hspoke : ∀ x∈A, ∃ g∈G, g x=false ∧ ∀ y∈A,y≠x → g y=true) :
    Shatters G A := by
  classical
  obtain ⟨g,hg,hgA⟩ := htop
  have combine (N : Finset X) (hNA : N⊆A) :
      ∃ f∈G,(∀ x∈A,x∉N → f x=true) ∧ ∀ x∈N,f x=false := by
    induction N using Finset.induction_on with
    | empty => exact ⟨g,hg,fun x hx _ => hgA x hx,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨haA,hsA⟩ := Finset.insert_subset_iff.mp hNA
      obtain ⟨f,hf,hft,hff⟩ := ih hsA
      obtain ⟨p,hp,hpa,hpt⟩ := hspoke a haA
      refine ⟨fun x => f x && p x,hc f hf p hp,?_,?_⟩
      · intro x hx hnot
        have hxa : x≠a := fun he => hnot (he ▸ Finset.mem_insert_self _ _)
        have hns : x∉s := fun hs => hnot (Finset.mem_insert_of_mem hs)
        simp [hft x hx hns,hpt x hx hxa]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hpa]
        · simp [hff x hx]
  intro b
  let N := A.filter (fun x => b x=false)
  obtain ⟨f,hf,hft,hff⟩ := combine N (Finset.filter_subset _ _)
  refine ⟨f,hf,?_⟩
  intro x hx
  cases he : b x
  · exact hff x (Finset.mem_filter.mpr ⟨hx,he⟩)
  · exact hft x hx (fun h => Bool.false_ne_true ((Finset.mem_filter.mp h).2.symm.trans he))

/-- Indexed signed stars force VC dimension at least their number of spokes. -/
theorem signed_indexed_star_lower {G : Set (X → Bool)} {b : X → Bool} {k r : ℕ}
    (hc : SignedMeetClosed G b) (hr : VCAtMost G r)
    (a : Fin k → X) (g : X → Bool) (w : Fin k → X → Bool)
    (hg : g∈G) (hw : ∀ i,w i∈G)
    (ht : ∀ j,flipLabels b g (a j)=true)
    (hs : ∀ i j,flipLabels b (w i) (a j)=decide (i≠j)) : k≤r := by
  classical
  have hinj : Function.Injective a := by
    intro i j e
    by_contra hne
    have h1 := hs i i
    have h2 := hs i j
    rw [e] at h1
    simp [hne] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)
  let A := Finset.univ.image a
  have hA : A.card=k := by rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  have htop : ∃ f∈flipClass b G,∀ x∈A,f x=true := by
    refine ⟨flipLabels b g,⟨⟨g,hg⟩,rfl⟩,?_⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact ht j
  have hspoke : ∀ x∈A,∃ f∈flipClass b G,f x=false ∧ ∀ y∈A,y≠x → f y=true := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨flipLabels b (w i),⟨⟨w i,hw i⟩,rfl⟩,by simpa using hs i i,?_⟩
    intro y hy hne
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have hij : i≠j := fun e => hne (congrArg a e.symm)
    simpa [hij] using hs i j
  have hh := flipClass_vc b hr A (topStar_shatters (flip_meetClosed hc) A htop hspoke)
  rwa [hA] at hh

abbrev IncDomain (n k : ℕ) := {s : Finset (Fin n) // s.card≤k}

def incRow {n k : ℕ} (i : Fin n) (s : IncDomain n k) : Bool := decide (i∈s.val)

def IncidenceClass (n k : ℕ) : Set (IncDomain n k → Bool) := Set.range (@incRow n k)

/-- A shattered set of t columns uses at least 2^(t-1) rows in each
column, since half of the distinct traces are positive there. -/
theorem incidence_vc {n k d : ℕ} (hk : k<2^d) :
    VCAtMost (IncidenceClass n k) d := by
  classical
  intro A hA
  by_contra hnot
  have hlt : d<A.card := Nat.lt_of_not_ge hnot
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
  let T := A.erase a
  let lab (v : ↑T → Bool) (x : IncDomain n k) : Bool :=
    if hx : x∈T then v ⟨x,hx⟩ else true
  have pick (v : ↑T → Bool) : ∃ i : Fin n, i∈a.val ∧ ∀ x∈A,incRow i x=lab v x := by
    obtain ⟨g,⟨i,rfl⟩,hfit⟩ := hA (lab v)
    refine ⟨i,?_,hfit⟩
    have he := hfit a ha
    simpa [incRow,lab,T] using he
  choose i hi hfit using pick
  let f (v : ↑T → Bool) : ↑a.val := ⟨i v,hi v⟩
  have hf : Function.Injective f := by
    intro v w he
    have he' : i v=i w := congrArg Subtype.val he
    funext x
    have hv := hfit v x.val (Finset.mem_of_mem_erase x.property)
    have hw := hfit w x.val (Finset.mem_of_mem_erase x.property)
    have hvw : lab v x.val=lab w x.val := hv.symm.trans (he' ▸ hw)
    simpa [lab,x.property] using hvw
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at hcard
  have hT : d≤T.card := by dsimp [T]; rw [Finset.card_erase_of_mem ha]; omega
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) hT
  exact (Nat.not_le_of_lt hk) (hpow.trans (hcard.trans a.property))

/-- k groups of k+1 rows, plus a spare, suffice to force a k-star
in every orientation. Each column is a group with one element omitted. -/
theorem incidence_piece_star {n k r : ℕ} (hk : 0<k)
    {G : Set (IncDomain n k → Bool)} {b : IncDomain n k → Bool}
    (hc : SignedMeetClosed G b) (hr : VCAtMost G r)
    (S : Finset (Fin n)) (hS : ∀ i∈S,incRow i∈G)
    (hbig : k*(k+1)+1≤S.card) : k≤r := by
  classical
  have hcard : Fintype.card (Option (Fin k × Fin (k+1)))≤Fintype.card ↑S := by
    simpa [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using hbig
  let e : Option (Fin k × Fin (k+1)) ↪ ↑S :=
    (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb hcard).trans (Fintype.equivFin _).symm.toEmbedding)
  let idx (z : Option (Fin k × Fin (k+1))) : Fin n := (e z).val
  have he : Function.Injective idx := fun _ _ h => e.injective (Subtype.ext h)
  have hidx (z : Option (Fin k × Fin (k+1))) : incRow (idx z)∈G := hS _ (e z).property
  let grp (i : Fin k) (j : Fin (k+1)) : Fin n := idx (some (i,j))
  have hg (i : Fin k) : Function.Injective (grp i) := by
    intro a c h
    have hh := he h
    exact (Prod.mk.inj (Option.some.inj hh)).2
  let col (i : Fin k) (j : Fin (k+1)) : IncDomain n k :=
    ⟨(Finset.univ.erase j).image (grp i),by
      rw [Finset.card_image_of_injective _ (hg i),Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin]
      omega⟩
  have hm (i : Fin k) (j t : Fin (k+1)) : grp i t∈(col i j).val ↔ t≠j := by
    simp [col,Finset.mem_image, hg i |>.eq_iff]
  have hout (i : Fin k) (j : Fin (k+1)) : idx none∉(col i j).val := by
    intro h
    obtain ⟨t,_,hh⟩ := Finset.mem_image.mp h
    have hh' := he hh
    contradiction
  have hother (i l : Fin k) (j t : Fin (k+1)) (hne : i≠l) :
      grp i t∉(col l j).val := by
    intro h
    obtain ⟨z,_,hh⟩ := Finset.mem_image.mp h
    exact hne (Prod.mk.inj (Option.some.inj (he hh))).1.symm
  by_cases hpos : ∃ i : Fin k,∀ j,b (col i j)=false
  · obtain ⟨i,hi⟩ := hpos
    let a (j : Fin k) := col i j.castSucc
    let g : IncDomain n k → Bool := incRow (grp i (Fin.last k))
    let w (j : Fin k) : IncDomain n k → Bool := incRow (grp i j.castSucc)
    apply signed_indexed_star_lower hc hr a g w (hidx _) (fun j => hidx _)
    · intro j
      have hne : Fin.last k≠j.castSucc := fun h => by have hh := congrArg Fin.val h; simp at hh; omega
      simp [flipLabels,a,g,incRow,hi,hm,hne]
    · intro j l
      have heq : j.castSucc≠l.castSucc ↔ j≠l := by simp
      simp [flipLabels,a,w,incRow,hi,hm,heq]
  · push Not at hpos
    choose j hj using hpos
    have hz (i : Fin k) : ∃ t : Fin (k+1),t≠j i := by
      by_cases h : (0 : Fin (k+1))=j i
      · refine ⟨⟨1,by omega⟩,?_⟩
        intro heq
        have hh := congrArg Fin.val (heq.trans h.symm)
        simp at hh
      · exact ⟨0,h⟩
    choose t ht using hz
    let a (i : Fin k) := col i (j i)
    let g : IncDomain n k → Bool := incRow (idx none)
    let w (i : Fin k) : IncDomain n k → Bool := incRow (grp i (t i))
    apply signed_indexed_star_lower hc hr a g w (hidx _) (fun i => hidx _)
    · intro i
      simp [flipLabels,a,g,incRow,hj,hout]
    · intro i l
      by_cases h : i=l
      · subst l
        simp [flipLabels,a,w,incRow,hj,hm,ht]
      · simp [flipLabels,a,w,incRow,hj,hother _ _ _ _ h,h]

/-- The bound holds even for ambient superclasses, with independent signs
per piece and an arbitrary number of pieces. -/
theorem ambient_incidence_cover_lower {n k r m : ℕ} (hk : 0<k) (hr : r<k)
    (G : Fin m → Set (IncDomain n k → Bool)) (b : Fin m → IncDomain n k → Bool)
    (hclosed : ∀ i,SignedMeetClosed (G i) (b i)) (hvc : ∀ i,VCAtMost (G i) r)
    (hcover : IncidenceClass n k⊆⋃ i,G i) :
    n≤m*(k*(k+1)) := by
  classical
  let S (i : Fin m) := (Finset.univ : Finset (Fin n)).filter (fun j => incRow j∈G i)
  have hS (i : Fin m) : (S i).card≤k*(k+1) := by
    by_contra h
    have hh := incidence_piece_star hk (hclosed i) (hvc i) (S i)
      (fun j hj => (Finset.mem_filter.mp hj).2) (by omega)
    omega
  have hsub : (Finset.univ : Finset (Fin n))⊆Finset.univ.biUnion S := by
    intro j _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover ⟨j,rfl⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ i,(S i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m,k*(k+1) := Finset.sum_le_sum (fun i _ => hS i)
    _ = _ := by simp

/-- The logarithmic VC upper bound is attained when k≥2^d-1 and
there are at least 2^d rows. -/
theorem incidence_shatters {n k d : ℕ} (hn : 2^d≤n) (hk : 2^d-1≤k) :
    ∃ A : Finset (IncDomain n k),A.card=d ∧ Shatters (IncidenceClass n k) A := by
  classical
  have hcard : Fintype.card (Fin d → Bool)≤Fintype.card (Fin n) := by
    simpa [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hn
  let e : (Fin d → Bool) ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb hcard).trans (Fintype.equivFin _).symm.toEmbedding)
  let zero : Fin d → Bool := fun _ => false
  let col (i : Fin d) : IncDomain n k :=
    ⟨((Finset.univ : Finset (Fin d → Bool)).filter (fun v => v i=true)).image e,by
      have hsub : (Finset.univ : Finset (Fin d → Bool)).filter (fun v => v i=true)⊆
          Finset.univ.erase zero := by
        intro v hv
        refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
        intro he
        have ht := (Finset.mem_filter.mp hv).2
        rw [he] at ht
        contradiction
      apply Finset.card_image_le.trans
      apply (Finset.card_le_card hsub).trans
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_bool]
      exact hk⟩
  have hm (v : Fin d → Bool) (i : Fin d) : e v∈(col i).val ↔ v i=true := by
    simp [col,e.injective.eq_iff]
  have hcol : Function.Injective col := by
    intro i j he
    by_contra hne
    let v (l : Fin d) := decide (l=i)
    have hi : e v∈(col i).val := (hm v i).mpr (by simp [v])
    have hj : v j=true := (hm v j).mp (he ▸ hi)
    simp [v,Ne.symm hne] at hj
  let A := Finset.univ.image col
  refine ⟨A,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hcol,Finset.card_univ,Fintype.card_fin]
  · intro b
    let v (i : Fin d) := b (col i)
    refine ⟨incRow (e v),⟨e v,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change decide (e v∈(col i).val)=v i
    cases hv : v i
    · have hn : ¬ e v∈(col i).val := fun h => Bool.false_ne_true (hv.symm.trans ((hm v i).mp h))
      simp [hn]
    · have hh := (hm v i).mpr hv
      simp [hh]

/-- For every proposed linear dimension factor, there is a fixed primal
VC bound for which NO domain-independent number of ambient pieces suffices. -/
theorem no_linear_ambient_signedMeet_cover (C : ℕ) :
    ∃ d : ℕ, 0<d ∧ ∀ M : ℕ, ∃ n k : ℕ, k≤2^d ∧ VCAtMost (IncidenceClass n k) d ∧
      ¬ ∃ m : ℕ,m≤M ∧ ∃ (G : Fin m → Set (IncDomain n k → Bool))
        (b : Fin m → IncDomain n k → Bool),
        (∀ i,SignedMeetClosed (G i) (b i)) ∧ (∀ i,VCAtMost (G i) (C*d)) ∧
        IncidenceClass n k⊆⋃ i,G i := by
  let a := 2*C+2
  let d := a+a
  let k := 2^d-1
  have hbase (t : ℕ) : t+1≤2^t := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  have hpow : (a+1)*(a+1)≤2^d := by
    dsimp [d]
    rw [pow_add]
    exact Nat.mul_le_mul (hbase a) (hbase a)
  have hpol : C*d+1<(a+1)*(a+1) := by
    dsimp [d,a]
    nlinarith
  have hgt : C*d<k := by dsimp [k]; omega
  have hk : k<2^d := by dsimp [k]; have := hbase d; omega
  refine ⟨d,by dsimp [d,a]; omega,fun M => ⟨M*(k*(k+1))+1,k,hk.le,incidence_vc hk,?_⟩⟩
  rintro ⟨m,hm,G,b,hclosed,hvc,hcover⟩
  have hh := ambient_incidence_cover_lower (by omega : 0<k) hgt G b hclosed hvc hcover
  have hmul := Nat.mul_le_mul_right (k*(k+1)) hm
  omega

#print axioms no_linear_ambient_signedMeet_cover

#print axioms topStar_shatters
#print axioms signed_indexed_star_lower
#print axioms incidence_vc
#print axioms incidence_shatters
#print axioms incidence_piece_star
#print axioms ambient_incidence_cover_lower
end SampleCompression.SeedResearch
