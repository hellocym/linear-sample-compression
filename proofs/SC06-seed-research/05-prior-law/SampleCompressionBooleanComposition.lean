import SampleCompressionXorFactors

/-! Same-domain Boolean composition of a fixed number of compressed
classes. Latent component labels are not observed; two marks per factor
and retained original example suffice to reconstruct their individual keys.
For bounded arity this has only constant overhead. -/
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

local instance markedTypeNonempty (U : Sample X) (m : ℕ) :
    Nonempty ((Fin m × Bool) → ↑U.powerset) :=
  ⟨fun _ => ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset U)⟩⟩

def BooleanComposition {m : ℕ} (H : Fin m → Set (X → Bool))
    (op : (Fin m → Bool) → Bool) : Set (X → Bool) :=
  {f | ∃ h : Fin m → X → Bool, (∀ i,h i∈H i) ∧ ∀ x,f x=op (fun i => h i x)}

noncomputable def markedRank (U : Sample X) (m k : ℕ) (hU : U.card≤k) :
    ((Fin m × Bool) → ↑U.powerset) ↪ Fin (2^(2*m*k)) := by
  classical
  have he : Fintype.card ((Fin m × Bool) → ↑U.powerset) ≤ 2^(2*m*k) := by
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_coe,Finset.card_powerset,← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      U.card*(m*2) = (2*m)*U.card := by ring
      _ ≤ (2*m)*k := Nat.mul_le_mul_left _ hU
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb he)

theorem boolean_composition_side {m : ℕ} (H : Fin m → Set (X → Bool))
    (op : (Fin m → Bool) → Bool) (r : Fin m → ℕ)
    (hc : ∀ i,Compressible (H i) (r i)) :
    SideCompressible (BooleanComposition H op) (∑ i,r i) (2*m*(∑ i,r i)) := by
  classical
  choose enc dec hok using hc
  let k := ∑ i,r i
  let out (U : Sample X) (Q : ((Fin m × Bool) → ↑U.powerset)) (x : X) : Bool :=
    op (fun i => dec i (((Q (i,false)).val.image (fun z => (z.1,false))) ∪
      ((Q (i,true)).val.image (fun z => (z.1,true)))) x)
  have pick : ∀ S,Realizable (BooleanComposition H op) S →
      ∃ (U : Sample X) (Q : ((Fin m × Bool) → ↑U.powerset)), U⊆S ∧ U.card≤k ∧ Fits (out U Q) S := by
    intro S hs
    obtain ⟨f,⟨h,hh,hf⟩,hfit⟩ := hs
    let latent (i : Fin m) : Sample X := S.image (fun p => (p.1,h i p.1))
    have hlatent (i : Fin m) : Realizable (H i) (latent i) := by
      refine ⟨h i,hh i,?_⟩
      intro x b hp
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hp
      exact (congrArg (fun v : X × Bool => h i v.1) he).symm.trans (Prod.mk.inj he).2
    let E (i : Fin m) := enc i (latent i)
    have hE (i : Fin m) := hok i (latent i) (hlatent i)
    let T := Finset.univ.biUnion E
    have hET (i : Fin m) : E i⊆T := fun p hp => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
    have hTc : T.card≤k := by
      calc
        _ ≤ ∑ i : Fin m,(E i).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin m,r i := Finset.sum_le_sum (fun i _ => (hE i).2.1)
        _ = _ := rfl
    let U := S.filter (fun p => p.1∈T.image Prod.fst)
    have hUS : U⊆S := Finset.filter_subset _ _
    have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
      intro p hp q hq he
      apply Prod.ext he
      exact (hfit p.1 p.2 hp).symm.trans (he.symm ▸ hfit q.1 q.2 hq)
    have hUc : U.card≤k := by
      rw [← Finset.card_image_of_injOn (hinj.mono hUS)]
      have hsub : U.image Prod.fst⊆T.image Prod.fst := by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hTc)
    let mark (i : Fin m) (b : Bool) := U.filter (fun z => (z.1,b)∈E i)
    let Q : ((Fin m × Bool) → ↑U.powerset) := fun ib => ⟨mark ib.1 ib.2,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    have himage (i : Fin m) (b : Bool) : (mark i b).image (fun z => (z.1,b)) =
        (E i).filter (fun p => p.2=b) := by
      ext p
      constructor
      · intro hp
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2,rfl⟩
      · intro hp
        obtain ⟨hpE,hpb⟩ := Finset.mem_filter.mp hp
        obtain ⟨z,hz,he⟩ := Finset.mem_image.mp ((hE i).1 hpE)
        have hzp : (z.1,b)=p := Prod.ext (Prod.mk.inj he).1 hpb.symm
        have hzU : z∈U := Finset.mem_filter.mpr ⟨hz,
          Finset.mem_image.mpr ⟨p,hET i hpE,(Prod.mk.inj he).1.symm⟩⟩
        exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hzU,hzp.symm ▸ hpE⟩,hzp⟩
    have hrec (i : Fin m) : ((Q (i,false)).val.image (fun z => (z.1,false))) ∪
        ((Q (i,true)).val.image (fun z => (z.1,true))) = E i := by
      change (mark i false).image (fun z => (z.1,false)) ∪
        (mark i true).image (fun z => (z.1,true)) = E i
      rw [himage i false,himage i true]
      ext p
      cases hb : p.2 <;> simp [hb]
    refine ⟨U,Q,hUS,hUc,?_⟩
    intro x y hxy
    have hcorrect (i : Fin m) : dec i (E i) x=h i x :=
      (hE i).2.2 x (h i x) (Finset.mem_image.mpr ⟨(x,y),hxy,rfl⟩)
    have he : out U Q x=f x := by
      unfold out
      simp only [hrec,hcorrect]
      exact (hf x).symm
    exact he.trans (hfit x y hxy)
  let code (S : Sample X) : Sample X × Fin (2^(2*m*k)) :=
    if hs : Realizable (BooleanComposition H op) S then
      let U := Classical.choose (pick S hs)
      let hU := Classical.choose_spec (pick S hs)
      let Q := Classical.choose hU
      let hu := (Classical.choose_spec hU).2.1
      (U,markedRank U m k hu Q)
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  let read (V : Sample X × Fin (2^(2*m*k))) : X → Bool :=
    if hV : V.1.card≤k then out V.1 (Function.invFun (markedRank V.1 m k hV) V.2)
    else fun _ => false
  refine ⟨code,read,?_⟩
  intro S hs
  let U := Classical.choose (pick S hs)
  let Q : ((Fin m × Bool) → ↑U.powerset) := Classical.choose (Classical.choose_spec (pick S hs))
  have hQ : U⊆S ∧ U.card≤k ∧ Fits (out U Q) S :=
    Classical.choose_spec (Classical.choose_spec (pick S hs))
  have he : code S=(U,markedRank U m k hQ.2.1 Q) := by
    simp only [code,dite_eq_left hs,U,Q]
  rw [he]
  refine ⟨hQ.1,hQ.2.1,?_⟩
  dsimp only [read]
  rw [dite_eq_left hQ.2.1,Function.leftInverse_invFun (markedRank U m k hQ.2.1).injective Q]
  exact hQ.2.2

theorem boolean_composition_compressible {m : ℕ} (H : Fin m → Set (X → Bool))
    (op : (Fin m → Bool) → Bool) (r : Fin m → ℕ)
    (hc : ∀ i,Compressible (H i) (r i)) :
    Compressible (BooleanComposition H op) ((9+6*m)*(∑ i,r i)+3) := by
  have hh := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (boolean_composition_side H op r hc)
  exact compressible_mono hh (by ring_nf; omega)

#print axioms boolean_composition_side
#print axioms boolean_composition_compressible
end SampleCompression.SeedResearch
