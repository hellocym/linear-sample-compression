import SampleCompressionPriorUnion
import Mathlib.Data.ZMod.Basic

/-! Same-domain structural factorization: an arbitrary number of XOR
factors from one fixed one-point-compressible class can be compressed
linearly. The factor indices and their order disappear by parity. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u}

def boolZ (b : Bool) : ZMod 2 := if b then 1 else 0
def zBool (z : ZMod 2) : Bool := decide (z=1)

theorem boolZ_zBool (z : ZMod 2) : boolZ (zBool z)=z := by
  revert z
  decide

theorem zBool_boolZ (b : Bool) : zBool (boolZ b)=b := by
  cases b <;> decide

theorem zmod_two_values (z : ZMod 2) : z=0 ∨ z=1 := by
  revert z
  decide

def XorClass (H : Set (X → Bool)) (k : ℕ) : Set (X → Bool) :=
  {f | ∃ h : Fin k → X → Bool, (∀ i,h i∈H) ∧
    ∀ x, f x=zBool (∑ i, boolZ (h i x))}

noncomputable def keyDelta (dec : Sample X → X → Bool) (x : X) (p : X × Bool) : ZMod 2 :=
  boolZ (dec {p} x)-boolZ (dec ∅ x)

theorem single_key_delta (dec : Sample X → X → Bool) (x : X)
    (T : Sample X) (hc : T.card≤1) :
    boolZ (dec T x)=boolZ (dec ∅ x)+∑ p∈T,keyDelta dec x p := by
  classical
  by_cases hz : T=∅
  · simp [hz]
  · have h1 : T.card=1 := by
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
      omega
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h1
    simp [keyDelta]

/-- Parity of identical component keys is all that the XOR decoder needs.
It does not need an identifier for any of the k original components. -/
theorem parity_fold_keys [DecidableEq X] {k : ℕ} (E : Fin k → Sample X)
    (T : Sample X) (hET : ∀ i,E i⊆T) (c : X × Bool → ZMod 2) :
    (∑ i,∑ p∈E i,c p) =
      ∑ p∈T.filter (fun p => ((Finset.univ.filter (fun i => p∈E i)).card:ZMod 2)=1),c p := by
  classical
  calc
    _ = ∑ i,∑ p∈T,if p∈E i then c p else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      have he : T.filter (fun p => p∈E i)=E i := by
        ext p
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨hET i h,h⟩⟩
      rw [he]
    _ = ∑ p∈T,∑ i,if p∈E i then c p else 0 := Finset.sum_comm
    _ = ∑ p∈T,((Finset.univ.filter (fun i => p∈E i)).card:ZMod 2)*c p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      rcases zmod_two_values ((Finset.univ.filter (fun i => p∈E i)).card:ZMod 2) with hz | hz
      · simp [hz]
      · simp [hz]

/-- Encode a repeated XOR by storing the parity of the singleton codewords
and the fixed baseline decoder. There are at most k marked latent labels.
The two marks on a retained original label distinguish true and false
latent labels. Their combined number, not their union cardinality alone,
is bounded by k. -/
theorem xor_two_part {H : Set (X → Bool)} (k : ℕ) (hc : Compressible H 1) :
    TwoPartCompressible (XorClass H k) k := by
  classical
  obtain ⟨enc,dec,hok⟩ := hc
  let out (Q : Sample X × Sample X) (x : X) : Bool :=
    zBool ((k:ZMod 2)*boolZ (dec ∅ x) +
      (∑ z∈Q.1,keyDelta dec x (z.1,false)) +
      (∑ z∈Q.2,keyDelta dec x (z.1,true)))
  have pick : ∀ S,Realizable (XorClass H k) S → ∃ Q : Sample X × Sample X,
      Q.1⊆S ∧ Q.2⊆S ∧ Q.1.card+Q.2.card≤k ∧ Fits (out Q) S := by
    intro S hs
    obtain ⟨f,⟨h,hh,hf⟩,hfit⟩ := hs
    let latent (i : Fin k) : Sample X := S.image (fun p => (p.1,h i p.1))
    have hlatent (i : Fin k) : Realizable H (latent i) := by
      refine ⟨h i,hh i,?_⟩
      intro x b hp
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hp
      exact (congrArg (fun v : X × Bool => h i v.1) he).symm.trans (Prod.mk.inj he).2
    let E (i : Fin k) := enc (latent i)
    have hE (i : Fin k) := hok (latent i) (hlatent i)
    let T := Finset.univ.biUnion E
    have hET (i : Fin k) : E i⊆T := fun p hp => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩
    have hTc : T.card≤k := by
      calc
        _ ≤ ∑ i : Fin k,(E i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k,1 := Finset.sum_le_sum (fun i _ => (hE i).2.1)
        _ = _ := by simp
    let P := T.filter (fun p => ((Finset.univ.filter (fun i => p∈E i)).card:ZMod 2)=1)
    have hP : P⊆T := Finset.filter_subset _ _
    have hPS (p : X × Bool) (hp : p∈P) : ∃ z∈S,z.1=p.1 := by
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (hP hp)
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp ((hE i).1 hi)
      exact ⟨z,hz,(Prod.mk.inj he).1⟩
    have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
      intro p hp q hq he
      apply Prod.ext he
      exact (hfit p.1 p.2 hp).symm.trans (he.symm ▸ hfit q.1 q.2 hq)
    let mark (b : Bool) : Sample X := S.filter (fun z => (z.1,b)∈P)
    have hmark (b : Bool) : mark b⊆S := Finset.filter_subset _ _
    have himage (b : Bool) : (mark b).image (fun z => (z.1,b)) =
        P.filter (fun p => p.2=b) := by
      ext p
      constructor
      · intro hp
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2,rfl⟩
      · intro hp
        obtain ⟨hpP,hpb⟩ := Finset.mem_filter.mp hp
        obtain ⟨z,hz,he⟩ := hPS p hpP
        have hzp : (z.1,b)=p := Prod.ext he hpb.symm
        exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hzp.symm ▸ hpP⟩,hzp⟩
    have hmarkinj (b : Bool) : Set.InjOn (fun z : X × Bool => (z.1,b)) (↑(mark b) : Set (X × Bool)) := by
      intro p hp q hq he
      have he' : (p.1,b) = (q.1,b) := he
      have hfst : p.1=q.1 := (Prod.mk.inj he').1
      exact hinj (hmark b hp) (hmark b hq) hfst
    have hmarkcard (b : Bool) : (mark b).card=(P.filter (fun p => p.2=b)).card := by
      rw [← himage b,Finset.card_image_of_injOn (hmarkinj b)]
    have hfilter : P.filter (fun p => ¬ p.2=false)=P.filter (fun p => p.2=true) := by
      ext p
      cases p.2 <;> simp_all
    have hmc : (mark false).card+(mark true).card≤k := by
      rw [hmarkcard false,hmarkcard true,← hfilter,Finset.card_filter_add_card_filter_not]
      exact (Finset.card_le_card hP).trans hTc
    refine ⟨(mark false,mark true),hmark false,hmark true,hmc,?_⟩
    intro x y hxy
    have hcorrect (i : Fin k) : dec (E i) x=h i x :=
      (hE i).2.2 x (h i x) (Finset.mem_image.mpr ⟨(x,y),hxy,rfl⟩)
    have hdelta : (∑ i, boolZ (h i x)) =
        (k:ZMod 2)*boolZ (dec ∅ x)+(∑ p∈P,keyDelta dec x p) := by
      calc
        _ = ∑ i, boolZ (dec (E i) x) := by simp only [hcorrect]
        _ = ∑ i, (boolZ (dec ∅ x)+∑ p∈E i,keyDelta dec x p) := by
          apply Finset.sum_congr rfl
          intro i _
          exact single_key_delta dec x (E i) (hE i).2.1
        _ = (k:ZMod 2)*boolZ (dec ∅ x)+(∑ i,∑ p∈E i,keyDelta dec x p) := by
          simp [Finset.sum_add_distrib,nsmul_eq_mul]
        _ = _ := by rw [parity_fold_keys E T hET]
    have hmarks (b : Bool) : (∑ z∈mark b,keyDelta dec x (z.1,b)) =
        ∑ p∈P.filter (fun p => p.2=b),keyDelta dec x p := by
      rw [← himage b,Finset.sum_image (hmarkinj b)]
    have hsum : (∑ z∈mark false,keyDelta dec x (z.1,false))+
        (∑ z∈mark true,keyDelta dec x (z.1,true)) =
        ∑ p∈P,keyDelta dec x p := by
      rw [hmarks false,hmarks true,← hfilter,Finset.sum_filter_add_sum_filter_not]
    have he : out (mark false,mark true) x=f x := by
      unfold out
      rw [add_assoc,hsum,← hdelta,← hf x]
    exact he.trans (hfit x y hxy)
  refine ⟨fun S => if hs : Realizable (XorClass H k) S then Classical.choose (pick S hs) else (∅,∅),out,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

theorem xor_repeated_compressible {H : Set (X → Bool)} (k : ℕ)
    (hc : Compressible H 1) : Compressible (XorClass H k) (15*k+3) := by
  have h := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (twoPart_side (xor_two_part k hc))
  exact compressible_mono h (by omega)

theorem xor_vc_one_compressible {H : Set (X → Bool)} (k : ℕ) (hd : VCAtMost H 1) :
    Compressible (XorClass H k) (15*k+3) :=
  xor_repeated_compressible k (SampleCompression.VCOne.compress_one hd)

#print axioms xor_two_part
#print axioms xor_vc_one_compressible
end SampleCompression.SeedResearch
