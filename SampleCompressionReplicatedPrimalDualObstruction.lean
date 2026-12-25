import SampleCompressionPullbackTrace

/-! SC06-E: duplication defeats both raw row-size and raw column-degree
criteria simultaneously even at VC dimension two, while the robust weak
trace bound stays eight. The pullback reduction removes this obstruction. -/
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

theorem pullback_vcAtMost {G : Set (Y → Bool)} {d : ℕ} (hG : VCAtMost G d)
    (pi : X → Y) : VCAtMost (PullbackClass G pi) d := by
  classical
  intro A hA
  have hInj : Set.InjOn pi (↑A : Set X) := by
    intro x hx y hy he
    by_contra hn
    obtain ⟨f,⟨g,hg,rfl⟩,hf⟩ := hA (fun z => decide (z=x))
    have hfx : g (pi x) = true := by simpa using hf x hx
    have hfy : g (pi y) = false := by simpa [Ne.symm hn] using hf y hy
    rw [he,hfy] at hfx
    contradiction
  have hsh : Shatters G (A.image pi) := by
    intro b
    obtain ⟨f,⟨g,hg,rfl⟩,hf⟩ := hA (b ∘ pi)
    refine ⟨g,hg,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hf x hx
  have hc := hG _ hsh
  simpa only [Finset.card_image_of_injOn hInj] using hc

/-- For arbitrary r one VC≤2 class/sample defeats the bounded-row and
bounded-column criteria even after any initial seed of at most r points.
Nevertheless every fixed trace system has an eight-point weak seed. -/
theorem replicated_primal_dual_obstruction (r : ℕ) :
    let V := Fin (2*r+3)
    let H := PullbackClass (SampleCompression.DimensionHalving.SmallSupport V 2)
      (Prod.fst : V×V → V)
    let S := negativeSample V
    VCAtMost H 2 ∧ Realizable H S ∧ RobustWeakTrace H 8 ∧
      ∀ pool : Sample (V×V) → Finset (V×V → Bool), IsTraceSystem H pool →
      ∀ K0 : Sample (V×V), K0 ⊆ S → K0.card ≤ r →
        (∃ g ∈ H, Fits g K0 ∧ r < (deviations g S).card) ∧
        (∃ p ∈ S, r < (badTraces (pool S) K0 p).card) := by
  classical
  let V := Fin (2*r+3)
  let H := PullbackClass (SampleCompression.DimensionHalving.SmallSupport V 2)
    (Prod.fst : V×V → V)
  let S := negativeSample V
  have hvc : VCAtMost H 2 :=
    pullback_vcAtMost (SampleCompression.DimensionHalving.smallSupport_vc 2) Prod.fst
  have hzero : (fun _ : V => false) ∈ SampleCompression.DimensionHalving.SmallSupport V 2 := by
    intro A hA
    have he : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact Bool.false_ne_true (hA x hx)
    simp [he]
  have hS : Realizable H S :=
    ⟨fun _ => false,⟨fun _ => false,hzero,rfl⟩,fun x y hp => (negativeSample_mem.mp hp).symm⟩
  refine ⟨hvc,hS,replicated_smallSupport_weak_trace 2 Prod.fst,?_⟩
  intro pool hpool K0 hK0 hK0c
  let B := K0.image (fun p => p.1.1)
  let U : Finset V := Finset.univ \ B
  have hBc : B.card ≤ r := Finset.card_image_le.trans hK0c
  have hUc : r+3 ≤ U.card := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let g (A : Finset V) (z : V×V) : Bool := decide (z.1 ∈ A)
  have hgH (A : Finset V) (hA : A.card ≤ 2) : g A ∈ H := by
    refine ⟨fun z => decide (z∈A),?_,rfl⟩
    intro W hW
    have hWA : W ⊆ A := by intro z hz; simpa using hW z hz
    exact (Finset.card_le_card hWA).trans hA
  have hg0 (A : Finset V) (hA : A ⊆ U) : Fits (g A) K0 := by
    intro z b hz
    have hb : b = false := negativeSample_mem.mp (hK0 hz)
    have hn : z.1 ∉ A := by
      intro ha
      have hu := hA ha
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨(z,b),hz,rfl⟩)
    simp [g,hn,hb]
  constructor
  · refine ⟨g {x},hgH {x} (by simp),hg0 {x} (Finset.singleton_subset_iff.mpr hx),?_⟩
    let e : V ↪ ((V×V)×Bool) :=
      ⟨fun z => ((x,z),false),fun a b h => congrArg (fun p : (V×V)×Bool => p.1.2) h⟩
    have hsub : Finset.univ.map e ⊆ deviations (g {x}) S := by
      intro p hp
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hp
      change ((x,z),false) ∈ deviations (g {x}) S
      exact Finset.mem_filter.mpr ⟨negativeSample_mem.mpr rfl,by simp [g]⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hcard
    change 2*r+3 ≤ _ at hcard
    change r < (deviations (g {x}) S).card
    omega
  · let p : (V×V)×Bool := ((x,x),false)
    have hp : p ∈ S := negativeSample_mem.mpr rfl
    refine ⟨p,hp,?_⟩
    have hpoolAll {f : V×V → Bool} (hf : f ∈ H) : f ∈ pool S := by
      obtain ⟨a,ha,he⟩ := (hpool S).2.1 f hf
      have haf : a=f := by
        funext z
        have hz : (z,false) ∈ S := negativeSample_mem.mpr rfl
        exact trace_eq_label he hz
      exact haf ▸ ha
    let A := U.erase x
    have hAcard : r < A.card := by
      dsimp [A]
      rw [Finset.card_erase_of_mem hx]
      omega
    have hbadmap : ∀ y ∈ A, g {x,y} ∈ badTraces (pool S) K0 p := by
      intro y hy
      have hyU := (Finset.mem_erase.mp hy).2
      have hpair : ({x,y} : Finset V) ⊆ U := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · rwa [Finset.mem_singleton.mp hz]
      have h2 : ({x,y} : Finset V).card ≤ 2 := by
        calc
          _ ≤ ({y} : Finset V).card+1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      exact Finset.mem_filter.mpr ⟨hpoolAll (hgH _ h2),hg0 _ hpair,by simp [p,g]⟩
    have hInj : Set.InjOn (fun y => g {x,y}) (↑A : Set V) := by
      intro y hy z hz he
      have hyx := (Finset.mem_erase.mp hy).1
      have h1 : g {x,y} (y,x) = true := by simp [g]
      change g {x,y} = g {x,z} at he
      have h2 : g {x,z} (y,x) = true := by rw [← he]; exact h1
      have hyz : y=x ∨ y=z := by simpa [g] using h2
      exact hyz.resolve_left hyx
    have hle : A.card ≤ (badTraces (pool S) K0 p).card :=
      Finset.card_le_card_of_injOn (fun y => g {x,y}) hbadmap hInj
    change r < (badTraces (pool S) K0 p).card
    omega

#print axioms pullback_vcAtMost
#print axioms replicated_primal_dual_obstruction
end SampleCompression.SeedResearch

