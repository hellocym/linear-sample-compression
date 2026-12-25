import SampleCompressionOneSidedFibers

/-! Adaptive local seed pools can be glued by a single observed pivot.
The pivot is not transmitted separately: the decoder unions candidate
pools for every retained pivot and both possibilities for its prior key
membership. This costs only log(2(r+1)+1) bits. -/
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

def DisagreementFiber (H : Set (X → Bool)) (base : X → Bool) (x : X) :
    Set (X → Bool) := {g | g∈H ∧ g x≠base x}

theorem adaptive_fiber_small_pool {H : Set (X → Bool)} {base : X → Bool}
    {r t L : ℕ} (hL : 2*(r+1)+1≤2^L)
    (hfib : ∀ x,SmallSeedPool (DisagreementFiber H base x) r t) :
    SmallSeedPool H (r+1) (t+L) := by
  classical
  choose P hPc hfit using hfib
  let Q (x : X) (K : Sample X) := if K.card≤r then P x K else ∅
  have hQ (x : X) (K : Sample X) : (Q x K).card≤2^t := by
    by_cases h : K.card≤r
    · simpa only [Q,ite_eq_left h] using hPc x K h
    · simp [Q,h]
  let add (U : Sample X) (z : X×Bool) := Q z.1 U ∪ Q z.1 (U.erase z)
  let pool (U : Sample X) := insert base (U.biUnion (add U))
  have hadd (U : Sample X) (z : X×Bool) : (add U z).card≤2^t+2^t :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hQ _ _) (hQ _ _))
  refine ⟨pool,?_,?_⟩
  · intro U hU
    calc
      (pool U).card ≤ (U.biUnion (add U)).card+1 := Finset.card_insert_le _ _
      _ ≤ (∑ z∈U,(add U z).card)+1 := Nat.add_le_add_right Finset.card_biUnion_le _
      _ ≤ (∑ _z∈U,(2^t+2^t))+1 :=
        Nat.add_le_add_right (Finset.sum_le_sum (fun z _ => hadd U z)) _
      _ = U.card*(2^t+2^t)+1 := by simp
      _ ≤ (r+1)*(2^t+2^t)+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hU) _
      _ ≤ (2*(r+1)+1)*2^t := by
        have hp : 1≤2^t := Nat.one_le_pow _ _ (by decide)
        calc
          _ ≤ (r+1)*(2^t+2^t)+2^t := Nat.add_le_add_left hp _
          _ = _ := by ring
      _ ≤ 2^L*2^t := Nat.mul_le_mul_right _ hL
      _ = 2^(t+L) := by rw [pow_add]; ring
  · intro S hs
    by_cases hb : Fits base S
    · exact ⟨∅,Finset.empty_subset _,by simp,base,Finset.mem_insert_self _ _,hb⟩
    · obtain ⟨g,hg,hgS⟩ := hs
      simp only [Fits,not_forall] at hb
      obtain ⟨x,y,hxy,hne⟩ := hb
      have hgf : g∈DisagreementFiber H base x :=
        ⟨hg,fun he => hne (he.symm.trans (hgS x y hxy))⟩
      obtain ⟨K,hKS,hKr,f,hf,hfS⟩ := hfit x S ⟨g,hgf,hgS⟩
      let z : X×Bool := (x,y)
      let U := insert z K
      have hzU : z∈U := Finset.mem_insert_self _ _
      have hUS : U⊆S := Finset.insert_subset_iff.mpr ⟨hxy,hKS⟩
      have hUr : U.card≤r+1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hKr 1)
      have hQK : f∈Q x K := by simpa only [Q,ite_eq_left hKr] using hf
      have hin : f∈add U z := by
        by_cases hz : z∈K
        · have he : U=K := Finset.insert_eq_of_mem hz
          apply Finset.mem_union_left
          simpa only [he,z] using hQK
        · have he : U.erase z=K := by
            ext p
            simp only [U,Finset.mem_erase,Finset.mem_insert]
            constructor
            · rintro ⟨hne',he'|hp⟩
              · exact (hne' he').elim
              · exact hp
            · intro hp
              exact ⟨fun e => hz (e ▸ hp),Or.inr hp⟩
          apply Finset.mem_union_right
          simpa only [he,z] using hQK
      exact ⟨U,hUS,hUr,f,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z,hzU,hin⟩),hfS⟩

theorem adaptive_fiber_compressible {H : Set (X → Bool)} {base : X → Bool}
    {r t L : ℕ} (hL : 2*(r+1)+1≤2^L)
    (hfib : ∀ x,SmallSeedPool (DisagreementFiber H base x) r t) :
    Compressible H (9*(r+1)+3*(t+L)+3) :=
  eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (side_of_small_pool (adaptive_fiber_small_pool hL hfib))

/-- An ordinary local scheme is a zero-bit local candidate pool. -/
theorem small_pool_of_compressible {H : Set (X → Bool)} {r : ℕ}
    (h : Compressible H r) : SmallSeedPool H r 0 := by
  classical
  obtain ⟨enc,dec,hok⟩ := h
  refine ⟨fun K => {dec K},by simp,?_⟩
  intro S hs
  obtain ⟨hKS,hKr,hfit⟩ := hok S hs
  exact ⟨enc S,hKS,hKr,dec _,Finset.mem_singleton_self _,hfit⟩

theorem adaptive_fiber_of_local_compression {H : Set (X → Bool)} {base : X → Bool}
    {r L : ℕ} (hL : 2*(r+1)+1≤2^L)
    (hfib : ∀ x,Compressible (DisagreementFiber H base x) r) :
    Compressible H (9*(r+1)+3*L+3) := by
  simpa using adaptive_fiber_compressible (t:=0) hL
    (fun x => small_pool_of_compressible (hfib x))

/-- A sample-dependent key chooses a local family, without assuming it is
the entire version space or that local families form a global cover. -/
def KeyedLocalCover (H : Set (X → Bool)) (F : Sample X → Set (X → Bool)) (a : ℕ) : Prop :=
  ∀ S,Realizable H S → ∃ K : Sample X,K⊆S ∧ K.card≤a ∧ Realizable (F K) S

/-- One-shot composition of a selection key and local key. Enumerating all
pairs of subsets of their union costs at most 2(a+r) bits, independent of
the domain, the number of local families or any ordering of the keys. -/
theorem keyed_cover_small_pool {H : Set (X → Bool)} {F : Sample X → Set (X → Bool)}
    {a r t : ℕ} (hcover : KeyedLocalCover H F a)
    (hfam : ∀ K,SmallSeedPool (F K) r t) : SmallSeedPool H (a+r) (t+2*(a+r)) := by
  classical
  choose P hPc hfit using hfam
  let Q (K V : Sample X) := if V.card≤r then P K V else ∅
  have hQ (K V : Sample X) : (Q K V).card≤2^t := by
    by_cases h : V.card≤r
    · simpa only [Q,ite_eq_left h] using hPc K V h
    · simp [Q,h]
  let R (U K : Sample X) := U.powerset.biUnion (Q K)
  let pool (U : Sample X) := U.powerset.biUnion (R U)
  have hR (U K : Sample X) : (R U K).card≤2^U.card*2^t := by
    calc
      _ ≤ ∑ V∈U.powerset,(Q K V).card := Finset.card_biUnion_le
      _ ≤ ∑ _V∈U.powerset,2^t := Finset.sum_le_sum (fun V _ => hQ K V)
      _ = _ := by simp [Finset.card_powerset]
  refine ⟨pool,?_,?_⟩
  · intro U hU
    have hp : 2^U.card≤2^(a+r) := Nat.pow_le_pow_right (by decide) hU
    calc
      _ ≤ ∑ K∈U.powerset,(R U K).card := Finset.card_biUnion_le
      _ ≤ ∑ _K∈U.powerset,2^U.card*2^t := Finset.sum_le_sum (fun K _ => hR U K)
      _ = 2^U.card*(2^U.card*2^t) := by simp [Finset.card_powerset]
      _ ≤ 2^(a+r)*(2^(a+r)*2^t) := Nat.mul_le_mul hp (Nat.mul_le_mul_right _ hp)
      _ = 2^(t+2*(a+r)) := by
        rw [show t+2*(a+r)=t+(a+r)+(a+r) by omega]
        simp only [pow_add]
        ring
  · intro S hs
    obtain ⟨K,hKS,hKa,hreal⟩ := hcover S hs
    obtain ⟨V,hVS,hVr,g,hg,hgS⟩ := hfit K S hreal
    let U := K∪V
    have hUS : U⊆S := Finset.union_subset hKS hVS
    have hUc : U.card≤a+r := (Finset.card_union_le _ _).trans (Nat.add_le_add hKa hVr)
    have hK : K∈U.powerset := Finset.mem_powerset.mpr Finset.subset_union_left
    have hV : V∈U.powerset := Finset.mem_powerset.mpr Finset.subset_union_right
    have hQmem : g∈Q K V := by simpa only [Q,ite_eq_left hVr] using hg
    have hRmem : g∈R U K := Finset.mem_biUnion.mpr ⟨V,hV,hQmem⟩
    exact ⟨U,hUS,hUc,g,Finset.mem_biUnion.mpr ⟨K,hK,hRmem⟩,hgS⟩

theorem keyed_cover_compressible {H : Set (X → Bool)} {F : Sample X → Set (X → Bool)}
    {a r t : ℕ} (hcover : KeyedLocalCover H F a)
    (hfam : ∀ K,SmallSeedPool (F K) r t) :
    Compressible H (15*(a+r)+3*t+3) := by
  have h := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (side_of_small_pool (keyed_cover_small_pool hcover hfam))
  exact compressible_mono h (by omega)

/-- Ordinary compression of local families is enough: both key segments
are encoded in one packet instead of repeatedly eliminating side bits. -/
theorem keyed_cover_of_local_compression {H : Set (X → Bool)} {F : Sample X → Set (X → Bool)}
    {a r : ℕ} (hcover : KeyedLocalCover H F a) (hfam : ∀ K,Compressible (F K) r) :
    Compressible H (15*(a+r)+3) := by
  simpa using keyed_cover_compressible (t:=0) hcover
    (fun K => small_pool_of_compressible (hfam K))

#print axioms keyed_cover_small_pool
#print axioms keyed_cover_compressible
#print axioms keyed_cover_of_local_compression

#print axioms adaptive_fiber_small_pool
#print axioms adaptive_fiber_compressible
#print axioms small_pool_of_compressible
#print axioms adaptive_fiber_of_local_compression
end SampleCompression.SeedResearch
