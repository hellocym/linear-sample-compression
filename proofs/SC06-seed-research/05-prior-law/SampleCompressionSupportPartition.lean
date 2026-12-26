import SampleCompressionSupportCopies

/-! On disjoint parts of the input, r VC-one classes form a VC-r
class with an ordinary r-point scheme. This realizes every copy test. -/
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I : Type} {r d : ℕ} {E : X → Finset I}

def mix (b : X → Fin r) (H : Fin r → Set (X → Bool)) : Set (X → Bool) :=
  {g | ∃ v : Fin r → X → Bool, (∀ j, v j ∈ H j) ∧ g = fun x => v (b x) x}

lemma mix_vc (b : X → Fin r) {H : Fin r → Set (X → Bool)}
    (hv : ∀ j, VCAtMost (H j) 1) : VCAtMost (mix b H) r := by
  intro S hs
  have he (j) : Shatters (H j) (S.filter fun x => b x = j) := by
    intro u
    obtain ⟨_,⟨v,hh,rfl⟩,fit⟩ := hs u
    refine ⟨v j,hh j,fun x hx => ?_⟩
    obtain ⟨hx,hj⟩ := Finset.mem_filter.mp hx
    simpa only [hj] using fit x hx
  rw [Finset.card_eq_sum_card_fiberwise (f := b) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact (Finset.sum_le_sum (fun j _ => hv j _ (he j))).trans_eq (by simp)

lemma mix_code (b : X → Fin r) {H : Fin r → Set (X → Bool)}
    (hv : ∀ j, VCAtMost (H j) 1) : Compressible (mix b H) r := by
  choose c u good using fun j => VCOne.compress_one (hv j)
  let part (S : Sample X) (j) := S.filter fun p => b p.1 = j
  let take (S : Sample X) := Finset.univ.biUnion fun j => c j (part S j)
  refine ⟨take,fun K x => u (b x) (part K (b x)) x,?_⟩
  rintro S ⟨_,⟨v,hv',rfl⟩,fit⟩
  have real (j) : Realizable (H j) (part S j) := by
    refine ⟨v j,hv' j,fun x y h => ?_⟩
    obtain ⟨hx,hj⟩ := Finset.mem_filter.mp h
    change b x = j at hj
    simpa only [hj] using fit x y hx
  have eq (j) : part (take S) j = c j (part S j) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
      have he := (Finset.mem_filter.mp ((good i _ (real i)).1 hi)).2
      rwa [← hj,he]
    intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hp⟩,
      (Finset.mem_filter.mp ((good j _ (real j)).1 hp)).2⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp ((good i _ (real i)).1 hi)).1
  · exact (Finset.card_biUnion_le_card_mul Finset.univ (fun j => c j (part S j)) 1
      (fun i _ => (good i _ (real i)).2.1)).trans_eq (by simp)
  intro x y hx
  change u (b x) (part (take S) (b x)) x = y
  rw [eq]
  exact (good _ _ (real _)).2.2 x y (Finset.mem_filter.mpr ⟨hx,rfl⟩)

/-- The tests may require both VC dimension and ordinary compression
of every local factor to be at most r. -/
def Test (E : X → Finset I) (r d : ℕ) : Prop :=
  ∀ H : I → Set (X → Bool), (∀ i, VCAtMost (H i) r) → (∀ i, Compressible (H i) r) →
    ∀ f : Table X I, VCAtMost (Model E f H) d

lemma test_copies (ht : Test E r d) (a : X → I → Fin r) : UniformVC (copies E a) d := by
  intro G hg f S hs
  let H (i) := mix (fun x => a x i) (fun j => G (i,j))
  let g (x : X) (v : I → Bool) := f x (fun p => if a x p.1 = p.2 then v p.1 else false)
  apply ht H (fun i => mix_vc _ (fun j => hg (i,j)))
    (fun i => mix_code _ (fun j => hg (i,j))) g S
  intro b
  obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := hs b
  let w (i) (x) := v (i,a x i) x
  refine ⟨_,⟨w,fun i => ⟨fun j => v (i,j),fun j => hv _,rfl⟩,rfl⟩,?_⟩
  intro x hx
  apply Eq.trans _ (he x hx)
  unfold combine g
  apply congrArg (f x)
  funext p
  obtain ⟨i,j⟩ := p
  by_cases hj : a x i = j <;> simp [mem_copies,w,hj]

variable [Fintype I]

theorem copies_lower (ht : Test E r d) : CopiesBound E r (64*d) :=
  fun a => lower (test_copies ht a)

theorem transfer {G : I → Set (X → Bool)} (ht : Test E r d) (hr : 0 < r)
    (hl : ∀ i, Compressible (G i) r) (f : Table X I) :
    Compressible (Model E f G) (7936*d) := by
  rw [show 7936*d = 124*(64*d) by ring]
  exact compress_copies (copies_lower ht) hr hl f

#print axioms mix_code
#print axioms copies_lower
#print axioms transfer

end SampleCompression.SeedResearch.Support
