import SampleCompressionExchangeLocal

/-! Only count patterns in the region of simultaneous low and high
splitting. The premise is finite even when the input domain is infinite. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

variable {m r L : ℕ}

def ZoneBound (H : Set (X → Bool)) (d t m : ℕ) :=
  ∀ A B : Sample X, A.card = t → B.card < 3*t → Disjoint (dom A) (dom B) →
    Realizable H (A ∪ B) → ∀ Z : Finset X, (↑Z : Set X) ⊆ zone H d (dom A) B →
    tr (version H (A ∪ B)) Z ≤ m

lemma version_vc (hd : VCAtMost H d) (A : Sample X) : VCAtMost (version H A) d := by
  intro U hu
  apply hd
  intro b
  obtain ⟨g,hg,fit⟩ := hu b
  exact ⟨g,hg.1,fit⟩

theorem zone_finite [Fintype X] (hd : VCAtMost H d) (hp : 0 < d) (ht : 0 < t)
    (hb : ZoneBound H d t (2^(r*L))) : Compressible H (4*t + 32*d*r + 6*L) := by
  apply compress
  intro F h
  obtain ⟨A,B,ac,bc,ds,hr,G,hg,hz⟩ := localize h hd ht (by omega)
  have le := Finset.card_union_le A B
  have lt := local_size (r := r) (L := L) hg hz (version_vc hd _) hp (by omega)
  exact lt.not_ge (hb _ _ ac bc ds hr _ (by simp))

open Compactness
variable {Y : Finset X}

def up (Y : Finset X) : ↥Y ↪ X := ⟨Subtype.val,Subtype.val_injective⟩

lemma dom_map (T : Sample ↥Y) : dom (T.map (sampleEmbed Y)) = (dom T).map (up Y) := by
  ext x
  simp only [dom,Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,rfl⟩
  rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact ⟨_,⟨p,hp,rfl⟩,rfl⟩

lemma version_map (T : Sample ↥Y) :
    version (Restrict H Y) T = Restrict (version H (T.map (sampleEmbed Y))) Y := by
  ext f
  constructor
  · rintro ⟨⟨g,hg,rfl⟩,fit⟩
    refine ⟨g,⟨hg,?_⟩,rfl⟩
    intro x b e
    obtain ⟨⟨y,c⟩,hy,eq⟩ := Finset.mem_map.mp e
    change (y.val,c) = (x,b) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact fit _ _ hy
  rintro ⟨g,⟨hg,fit⟩,rfl⟩
  exact ⟨⟨g,hg,rfl⟩,fun x b e => fit _ _ (Finset.mem_map.mpr ⟨(x,b),e,rfl⟩)⟩

lemma tr_map (H : Set (X → Bool)) (S : Finset ↥Y) :
    tr (Restrict H Y) S = tr H (S.map (up Y)) := by
  have lab (g : X → Bool) :
      (label S (fun x => g x.val)).map (up Y) = label (S.map (up Y)) g := by
    ext x
    simp only [label,Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨y,⟨hy,he⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,he⟩
    rintro ⟨⟨y,hy,rfl⟩,he⟩
    exact ⟨y,⟨hy,he⟩,rfl⟩
  let e : Finset ↥Y ↪ Finset X := ⟨Finset.map (up Y), Finset.map_injective _⟩
  have eq : (patterns S (Restrict H Y)).map e = patterns (S.map (up Y)) H := by
    ext U
    rw [Finset.mem_map,realizes]
    constructor
    · rintro ⟨W,hw,rfl⟩
      obtain ⟨_,⟨g,hg,rfl⟩,rfl⟩ := realizes.mp hw
      exact ⟨g,hg,(lab g).symm⟩
    rintro ⟨g,hg,rfl⟩
    exact ⟨_,mem_patterns S (show (fun x : ↥Y => g x.val) ∈ Restrict H Y from
      ⟨g,hg,rfl⟩),lab g⟩
  rw [tr,tr,← eq,Finset.card_map]

lemma mapped_insert {U : Type} (f : U ↪ X) (S : Finset U) (y : U) :
    (insert y S).map f = insert (f y) (S.map f) := Finset.map_insert _ _ _

lemma split_map (H : Set (X → Bool)) {S : Finset ↥Y} {y : ↥Y} (hy : y ∉ S) :
    tr (either (Restrict H Y) S y) S =
      tr (either H (S.map (up Y)) y.val) (S.map (up Y)) := by
  have ne : up Y y ∉ S.map (up Y) := by simpa only [Finset.mem_map'] using hy
  have he := (tr_step (Restrict H Y) hy).symm.trans (tr_map H _)
  have map := mapped_insert (up Y) S y
  have ee := he.trans ((congrArg (tr H) map).trans (tr_step H ne))
  rw [tr_map] at ee
  exact Nat.add_left_cancel ee

#print axioms zone_finite
#print axioms split_map

end SampleCompression.SeedResearch.Exchange
