import SampleCompressionSideInformation
import SampleCompressionCompactness

/-! Transport bridge for the published Lean companion, which uses universe
Type. A proof on finite ordinal domains Fin n suffices to eliminate side
information in the original arbitrary-universe model by compactness. -/

namespace SampleCompression.FiniteTransport

universe u v
variable {X : Type u} {Y : Type v}
open SampleCompression.Compactness
open SampleCompression.SideInformation

def PullClass (e : X ≃ Y) (H : Set (X → Bool)) : Set (Y → Bool) :=
  {g | (fun x => g (e x)) ∈ H}

def mapE (e : X ≃ Y) (S : Sample X) : Sample Y :=
  S.map (e.toEmbedding.prodMap (Function.Embedding.refl Bool))

@[simp] lemma mem_mapE (e : X ≃ Y) (S : Sample X) (y : Y) (b : Bool) :
    (y,b) ∈ mapE e S ↔ (e.symm y,b) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨x,c⟩,hp,he⟩ := Finset.mem_map.mp h
    have hx : e x = y := congrArg Prod.fst he
    have hc : c = b := congrArg Prod.snd he
    subst c
    rw [← hx,Equiv.symm_apply_apply]
    exact hp
  · intro h
    refine Finset.mem_map.mpr ⟨(e.symm y,b),h,?_⟩
    change (e (e.symm y),b) = (y,b)
    simp

@[simp] lemma mapE_symm_mapE (e : X ≃ Y) (S : Sample X) :
    mapE e.symm (mapE e S) = S := by
  ext p
  rcases p with ⟨x,b⟩
  simp

lemma mapE_mono (e : X ≃ Y) {S T : Sample X} (h : S ⊆ T) :
    mapE e S ⊆ mapE e T :=
  Finset.map_subset_map.mpr h

@[simp] lemma card_mapE (e : X ≃ Y) (S : Sample X) : (mapE e S).card = S.card :=
  Finset.card_map _

@[simp] lemma pullClass_symm (e : X ≃ Y) (H : Set (X → Bool)) :
    PullClass e.symm (PullClass e H) = H := by
  ext g
  change (fun x => g (e.symm (e x))) ∈ H ↔ g ∈ H
  simp

lemma vc_equiv (e : X ≃ Y) {H : Set (X → Bool)} {d : ℕ}
    (hd : VCAtMost H d) : VCAtMost (PullClass e H) d := by
  classical
  intro B hB
  let A := B.map e.symm.toEmbedding
  have hA : Shatters H A := by
    intro b
    obtain ⟨f,hf,hfit⟩ := hB (fun y => b (e.symm y))
    refine ⟨fun x => f (e x),hf,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    change f (e (e.symm y)) = b (e.symm y)
    simpa only [Equiv.apply_symm_apply] using hfit y hy
  simpa only [A,Finset.card_map] using hd A hA

lemma realizable_pull_equiv (e : X ≃ Y) {H : Set (X → Bool)} {S : Sample Y}
    (hS : Realizable (PullClass e H) S) : Realizable H (mapE e.symm S) := by
  obtain ⟨g,hg,hfit⟩ := hS
  refine ⟨fun x => g (e x),hg,?_⟩
  intro x b hb
  exact hfit (e x) b (mem_mapE e.symm S x b |>.mp hb)

theorem side_equiv (e : X ≃ Y) {H : Set (X → Bool)} {k b : ℕ}
    (h : SideCompressible H k b) : SideCompressible (PullClass e H) k b := by
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun S => (mapE e (enc (mapE e.symm S)).1,(enc (mapE e.symm S)).2),
    fun U y => dec (mapE e.symm U.1,U.2) (e.symm y),?_⟩
  intro S hs
  obtain ⟨hsub,hcard,hfit⟩ := hok (mapE e.symm S) (realizable_pull_equiv e hs)
  refine ⟨?_,by simpa only [card_mapE] using hcard,?_⟩
  · have hm := mapE_mono e hsub
    have he : mapE e (mapE e.symm S) = S := mapE_symm_mapE e.symm S
    rw [he] at hm
    exact hm
  · intro y c hy
    change dec (mapE e.symm (mapE e (enc (mapE e.symm S)).1),
      (enc (mapE e.symm S)).2) (e.symm y) = c
    rw [mapE_symm_mapE]
    apply hfit (e.symm y) c
    apply (mem_mapE e.symm S (e.symm y) c).mpr
    change (e (e.symm y),c) ∈ S
    simpa only [Equiv.apply_symm_apply] using hy

theorem compressible_equiv (e : X ≃ Y) {H : Set (X → Bool)} {k : ℕ}
    (h : Compressible H k) : Compressible (PullClass e H) k := by
  apply zeroBits
  apply side_equiv e
  obtain ⟨enc,dec,hok⟩ := h
  exact ⟨fun S => (enc S,⟨0,by decide⟩),fun U => dec U.1,hok⟩

theorem side_restrict {H : Set (X → Bool)} {k b : ℕ}
    (hc : SideCompressible H k b) (A : Finset X) :
    SideCompressible (Restrict H A) k b := by
  classical
  obtain ⟨enc,dec,hok⟩ := hc
  refine ⟨fun S => (pull A (enc (S.map (sampleEmbed A))).1,(enc (S.map (sampleEmbed A))).2),
    fun U x => dec (U.1.map (sampleEmbed A),U.2) x,?_⟩
  intro S hS
  obtain ⟨hsub,hcard,hfit⟩ := hok _ (realizable_map hS)
  have hs : ∀ p ∈ (enc (S.map (sampleEmbed A))).1, p.1 ∈ A := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp (hsub hp)
    exact q.1.property
  have hmap := map_pull A (enc (S.map (sampleEmbed A))).1 hs
  refine ⟨?_,?_,?_⟩
  · apply (Finset.map_subset_map (f := sampleEmbed A)).mp
    rw [hmap]
    exact hsub
  · change (pull A (enc (S.map (sampleEmbed A))).1).card ≤ k
    rw [← Finset.card_map (sampleEmbed A),hmap]
    exact hcard
  · intro x y hxy
    change dec ((pull A (enc (S.map (sampleEmbed A))).1).map (sampleEmbed A),
      (enc (S.map (sampleEmbed A))).2) x = y
    rw [hmap]
    have hmem : sampleEmbed A (x,y) ∈ S.map (sampleEmbed A) :=
      Finset.mem_map.mpr ⟨(x,y),hxy,rfl⟩
    exact hfit x y hmem

/-- Enough to prove the published theorem in universe 0 on finite ordinal domains. -/
def FinBitElimination : Prop :=
  ∀ n : ℕ, ∀ (H : Set (Fin n → Bool)) (k b : ℕ),
    0 < k+b → SideCompressible H k b → Compressible H (9*k+3*b+3)

theorem bitElimination_of_fin (h : FinBitElimination) : BitElimination.{u} := by
  classical
  intro X H k b hpos hc
  apply compressible_of_finite_restrictions
  intro A
  let e := Fintype.equivFin A
  have hs := side_equiv e (side_restrict hc A)
  have hfin := h _ _ _ _ hpos hs
  have ht := compressible_equiv e.symm hfin
  simpa only [pullClass_symm] using ht

/-- The analogous finite-domain transfer for the side-free quadratic theorem. -/
def FinQuadraticNoBits : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∀ (H : Set (Fin n → Bool)) (d : ℕ),
    VCAtMost H d → Compressible H (C*d*d)

theorem quadraticNoBits_of_fin (h : FinQuadraticNoBits) : QuadraticNoBits.{u} := by
  classical
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro X H d hd
  apply compressible_of_finite_restrictions
  intro A
  let e := Fintype.equivFin A
  have hvc := vc_equiv e (vcAtMost_restrict hd A)
  have hfin := hC _ _ _ hvc
  have ht := compressible_equiv e.symm hfin
  simpa only [pullClass_symm] using ht

#print axioms side_restrict
#print axioms side_equiv
#print axioms bitElimination_of_fin
#print axioms quadraticNoBits_of_fin
end SampleCompression.FiniteTransport
