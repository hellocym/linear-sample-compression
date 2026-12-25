import SampleCompressionSeedResearch
import SampleCompressionUpstreamAdapter

/-! SC06-E: adaptive candidate pools derived from a compressible baseline class.
Unlike a fixed small menu, the baseline class can be arbitrarily large.
The seed stores a compressed agreement sample and its exceptions. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial SampleCompression.SideInformation
universe u
variable {X : Type u}

/-- Each sample has a baseline in G making at most r mistakes on that sample.
No bound on the cardinality of G is required. -/
def AdaptiveCover (H G : Set (X → Bool)) (r : ℕ) : Prop :=
  ∀ S, Realizable H S → ∃ g ∈ G, (deviations g S).card ≤ r

/-- A key determines at most 2^t candidates, one of which fits the original
sample. The decoder never receives the original sample. -/
def SmallSeedPool (H : Set (X → Bool)) (r t : ℕ) : Prop :=
  ∃ pool : Sample X → Finset (X → Bool),
    (∀ K, K.card ≤ r → (pool K).card ≤ 2^t) ∧
    ∀ S, Realizable H S → ∃ K : Sample X,
      K ⊆ S ∧ K.card ≤ r ∧ ∃ g ∈ pool K, Fits g S

lemma override_fits [DecidableEq X] {H : Set (X → Bool)} {S K : Sample X} {g : X → Bool}
    (hr : Realizable H S) (hKS : K ⊆ S) (hg : Fits g (S \ K)) :
    Fits (writeKey g K) S := by
  classical
  obtain ⟨f,_,hf⟩ := hr
  intro x y hy
  have hc : ∀ b, (x,b) ∈ K → b = y := fun b hb =>
    (hf x b (hKS hb)).symm.trans (hf x y hy)
  by_cases hk : (x,y) ∈ K
  · cases y
    · have hn : (x,true) ∉ K := fun ht => by have := hc true ht; contradiction
      simp [writeKey,hn,hk]
    · simp [writeKey,hk]
  · have hn : ∀ b, (x,b) ∉ K := fun b hb => hk (hc b hb ▸ hb)
    have hh := hg x y (Finset.mem_sdiff.mpr ⟨hy,hk⟩)
    simpa [writeKey,hn true,hn false] using hh

/-- The adaptive pool is indexed by all subsets of the seed, interpreted as
possible compressed keys for G. All known labels in the seed are overwritten. -/
theorem small_pool_of_adaptive_cover {H G : Set (X → Bool)} {r k : ℕ}
    (hcover : AdaptiveCover H G r) (hcomp : Compressible G k) :
    SmallSeedPool H (r+k) (r+k) := by
  classical
  obtain ⟨enc,dec,hok⟩ := hcomp
  let pool (K : Sample X) := K.powerset.image (fun A => writeKey (dec A) K)
  refine ⟨pool,?_,?_⟩
  · intro K hK
    calc
      (pool K).card ≤ K.powerset.card := Finset.card_image_le
      _ = 2^K.card := Finset.card_powerset _
      _ ≤ 2^(r+k) := Nat.pow_le_pow_right (by decide) hK
  · intro S hS
    obtain ⟨g,hg,hr⟩ := hcover S hS
    let E := deviations g S
    let T := S \ E
    have hreal : Realizable G T := by
      refine ⟨g,hg,?_⟩
      intro x b hb
      obtain ⟨hbS,hbE⟩ := Finset.mem_sdiff.mp hb
      by_contra hne
      exact hbE (Finset.mem_filter.mpr ⟨hbS,Ne.symm hne⟩)
    let Q := enc T
    obtain ⟨hQsub,hQcard,hQfit⟩ := hok T hreal
    let K := E ∪ Q
    have hES : E ⊆ S := Finset.filter_subset _ _
    have hQS : Q ⊆ S := hQsub.trans Finset.sdiff_subset
    have hKS : K ⊆ S := Finset.union_subset hES hQS
    have hKcard : K.card ≤ r+k :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add hr hQcard)
    have hfit : Fits (dec Q) (S \ K) := by
      intro x b hb
      obtain ⟨hbS,hbK⟩ := Finset.mem_sdiff.mp hb
      exact hQfit x b (Finset.mem_sdiff.mpr ⟨hbS,fun he => hbK (Finset.mem_union_left _ he)⟩)
    refine ⟨K,hKS,hKcard,writeKey (dec Q) K,?_,override_fits hS hKS hfit⟩
    exact Finset.mem_image.mpr ⟨Q,Finset.mem_powerset.mpr Finset.subset_union_right,rfl⟩

theorem uniform_mass_of_small_pool {H : Set (X → Bool)} {r t : ℕ}
    (h : SmallSeedPool H r t) : UniformSeedMass H r t := by
  classical
  obtain ⟨pool,hcard,hfit⟩ := h
  refine ⟨pool,?_⟩
  intro S hs
  obtain ⟨K,hKS,hKr,g,hg,hgf⟩ := hfit S hs
  have hp : 0 < (versions (pool K) S).card :=
    Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hgf⟩⟩
  exact ⟨K,hKS,hKr,hp,(hcard K hKr).trans (by
    have hh := Nat.mul_le_mul_left (2^t) hp
    simpa using hh)⟩

/-- List selection can be transmitted as at most t bits, without the
additional majority stage. -/
theorem side_of_small_pool {H : Set (X → Bool)} {r t : ℕ}
    (h : SmallSeedPool H r t) : SideCompressible H r t := by
  classical
  obtain ⟨pool,hcard,hfit⟩ := h
  let rank (K : Sample X) (hk : K.card ≤ r) : ↥(pool K) ↪ Fin (2^t) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
      simpa only [Fintype.card_coe] using hcard K hk))
  let read (p : Sample X × Fin (2^t)) : X → Bool :=
    if hk : p.1.card ≤ r then
      if he : ∃ g : ↥(pool p.1), rank p.1 hk g = p.2 then
        (Classical.choose he).val
      else fun _ => false
    else fun _ => false
  have hp : ∀ S, Realizable H S → ∃ K j, K ⊆ S ∧ K.card ≤ r ∧ Fits (read (K,j)) S := by
    intro S hs
    obtain ⟨K,hKS,hKr,g,hg,hgf⟩ := hfit S hs
    let w : ↥(pool K) := ⟨g,hg⟩
    let j := rank K hKr w
    refine ⟨K,j,hKS,hKr,?_⟩
    have he : ∃ g : ↥(pool K), rank K hKr g = j := ⟨w,rfl⟩
    have hw : Classical.choose he = w :=
      (rank K hKr).injective (Classical.choose_spec he)
    simpa only [read,dite_eq_left hKr,dite_eq_left he,hw,w] using hgf
  let enc (S : Sample X) : Sample X × Fin (2^t) :=
    if hs : Realizable H S then
      (Classical.choose (hp S hs),Classical.choose (Classical.choose_spec (hp S hs)))
    else (∅,⟨0,Nat.pow_pos (by decide)⟩)
  refine ⟨enc,read,?_⟩
  intro S hs
  simpa only [enc,dite_eq_left hs] using
    Classical.choose_spec (Classical.choose_spec (hp S hs))

/-- Unconditional (using the verified upstream SC05 bit-elimination theorem).
The previous finite global-menu condition is not needed. -/
theorem compressible_of_adaptive_cover {H G : Set (X → Bool)} {r k : ℕ}
    (hcover : AdaptiveCover H G r) (hcomp : Compressible G k) :
    Compressible H (12*(r+k)+3) := by
  have hs := side_of_small_pool (small_pool_of_adaptive_cover hcover hcomp)
  have hc := eliminate_all SampleCompression.FiniteTransport.bit_elimination hs
  exact compressible_mono hc (by omega)

#print axioms small_pool_of_adaptive_cover
#print axioms uniform_mass_of_small_pool
#print axioms side_of_small_pool
#print axioms compressible_of_adaptive_cover
end SampleCompression.SeedResearch

