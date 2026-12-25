import SampleCompressionAdaptivePool
import Mathlib.Data.Fintype.BigOperators

/-! Obstruction to a single global low-dimensional approximate baseline. -/
namespace SampleCompression.SeedResearch
open SampleCompression.Combinatorial
/-- Replicate each of n independent bits on m coordinates. -/
def ReplicatedCube (n m : ℕ) : Set (Fin n × Fin m → Bool) :=
  {f | ∃ b : Fin n → Bool, ∀ x, f x = b x.1}

theorem replicatedCube_vc (n m : ℕ) : VCAtMost (ReplicatedCube n m) n := by
  classical
  intro A hA
  have hinj : Set.InjOn Prod.fst (↑A : Set (Fin n × Fin m)) := by
    intro x hx y hy hxy
    by_contra hn
    obtain ⟨f,⟨b,hb⟩,hf⟩ := hA (fun z => decide (z=x))
    have hfx : f x = true := by simpa using hf x hx
    have hfy : f y = false := by simpa [Ne.symm hn] using hf y hy
    have he : f x = f y := by rw [hb,hb,hxy]
    rw [hfx,hfy] at he
    contradiction
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Cardinality obstruction to replacing an adaptive pool by one global
lower-VC class within a uniformly bounded number of sample disagreements.
Even allowing improper baselines does not evade the obstruction. -/
theorem replicatedCube_cover_vc {n m r q : ℕ} {G : Set (Fin n × Fin m → Bool)}
    (hm : 2^n*r < m) (hG : AdaptiveCover (ReplicatedCube n m) G r)
    (hvc : VCAtMost G q) : n ≤ q := by
  classical
  let e (b : Fin n → Bool) : (Fin n × Fin m) ↪ ((Fin n × Fin m) × Bool) :=
    ⟨fun x => (x,b x.1),fun x y he => congrArg Prod.fst he⟩
  let S (b : Fin n → Bool) : Sample (Fin n × Fin m) := Finset.univ.map (e b)
  have hr (b : Fin n → Bool) : Realizable (ReplicatedCube n m) (S b) := by
    refine ⟨fun x => b x.1,⟨b,fun _ => rfl⟩,?_⟩
    intro x c hx
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hx
    have he : y = x := congrArg Prod.fst hy
    subst y
    exact congrArg Prod.snd hy
  choose g hg hdis using fun b => hG (S b) (hr b)
  let bad (b : Fin n → Bool) : Finset (Fin n × Fin m) :=
    Finset.univ.filter fun x => g b x ≠ b x.1
  have hbad (b : Fin n → Bool) : (bad b).card ≤ r := by
    have he : (bad b).map (e b) = deviations (g b) (S b) := by
      ext z
      constructor
      · intro hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩,?_⟩
        exact Ne.symm (Finset.mem_filter.mp hx).2
      · intro hz
        obtain ⟨hz,hneq⟩ := Finset.mem_filter.mp hz
        obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hneq⟩,rfl⟩
    rw [← Finset.card_map (e b),he]
    exact hdis b
  let B : Finset (Fin n × Fin m) := Finset.univ.biUnion bad
  have hB : B.card ≤ 2^n*r := by
    calc
      B.card ≤ ∑ b : Fin n → Bool, (bad b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b : Fin n → Bool, r := Finset.sum_le_sum fun b _ => hbad b
      _ = 2^n*r := by simp
  have hgood (i : Fin n) : ∃ j : Fin m, (i,j) ∉ B := by
    by_contra he
    push Not at he
    let f : Fin m ↪ Fin n × Fin m := ⟨fun j => (i,j),fun j k h => congrArg Prod.snd h⟩
    have hsub : (Finset.univ.map f) ⊆ B := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
      exact he j
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hh
    omega
  choose j hj using hgood
  let f : Fin n ↪ Fin n × Fin m := ⟨fun i => (i,j i),fun i k h => congrArg Prod.fst h⟩
  let A := Finset.univ.map f
  have hA : Shatters G A := by
    intro lab
    let b (i : Fin n) := lab (i,j i)
    refine ⟨g b,hg b,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    by_contra hne
    apply hj i
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩⟩
  simpa [A] using hvc A hA

/-- No bounded-radius, single global lower-dimensional baseline can halve
VC dimension in general; seed-dependent baselines remain necessary. -/
theorem global_approximate_halving_obstruction (r : ℕ) :
    ∃ (X : Type) (H : Set (X → Bool)), VCAtMost H 2 ∧
      ∀ G : Set (X → Bool), VCAtMost G 1 → ¬ AdaptiveCover H G r := by
  refine ⟨Fin 2 × Fin (4*r+1),ReplicatedCube 2 (4*r+1),replicatedCube_vc _ _,?_⟩
  intro G hvc hc
  have hm : 2^2*r < 4*r+1 := by omega
  have hh := replicatedCube_cover_vc hm hc hvc
  omega

#print axioms replicatedCube_vc
#print axioms replicatedCube_cover_vc
#print axioms global_approximate_halving_obstruction

end SampleCompression.SeedResearch

