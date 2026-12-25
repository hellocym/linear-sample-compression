import SampleCompressionAmbientObstruction

/-! A flexible seed pool can solve the very incidence classes that defeat
ambient signed-meet covers. A single disagreement with a fixed baseline
identifies a small fiber, and the baseline itself handles all other samples. -/
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

def OneSidedSmallFibers (H : Set (X → Bool)) (base : X → Bool) (t : ℕ) : Prop :=
  ∀ x,∃ C : Finset (X → Bool),C.card≤2^t ∧ ∀ h∈H,h x≠base x → h∈C

theorem small_pool_of_one_sided_fibers {H : Set (X → Bool)} {base : X → Bool} {t : ℕ}
    (hfib : OneSidedSmallFibers H base t) : SmallSeedPool H 1 t := by
  classical
  choose C hcard hc using hfib
  let pool (K : Sample X) := if h : K.Nonempty then C (Classical.choose h).1 else {base}
  refine ⟨pool,?_,?_⟩
  · intro K _
    by_cases h : K.Nonempty
    · simpa only [pool,dite_eq_left h] using hcard (Classical.choose h).1
    · simp only [pool,dite_eq_right h,Finset.card_singleton]
      exact Nat.one_le_pow _ _ (by decide)
  · intro S hs
    by_cases hb : Fits base S
    · refine ⟨∅,Finset.empty_subset _,by simp,base,?_,hb⟩
      simp [pool]
    · obtain ⟨g,hg,hfit⟩ := hs
      simp only [Fits,not_forall] at hb
      obtain ⟨x,y,hxy,hne⟩ := hb
      let K : Sample X := {(x,y)}
      have hK : K.Nonempty := ⟨(x,y),by simp [K]⟩
      have he : Classical.choose hK=(x,y) := Finset.mem_singleton.mp (Classical.choose_spec hK)
      have hgc : g∈C x := hc x g hg (fun heq => hne (heq.symm.trans (hfit x y hxy)))
      refine ⟨K,Finset.singleton_subset_iff.mpr hxy,by simp [K],g,?_,hfit⟩
      simpa only [pool,dite_eq_left hK,he] using hgc

theorem compressible_of_one_sided_fibers {H : Set (X → Bool)} {base : X → Bool} {t : ℕ}
    (hfib : OneSidedSmallFibers H base t) : Compressible H (3*t+12) := by
  have h := eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (side_of_small_pool (small_pool_of_one_sided_fibers hfib))
  exact compressible_mono h (by omega)

theorem incidence_one_sided_fibers {n k t : ℕ} (hk : k≤2^t) :
    OneSidedSmallFibers (IncidenceClass n k) (fun _ => false) t := by
  classical
  intro x
  refine ⟨x.val.image incRow,Finset.card_image_le.trans (x.property.trans hk),?_⟩
  rintro _ ⟨i,rfl⟩ hne
  have hi : i∈x.val := by simpa [incRow] using hne
  exact Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem incidence_small_seed_pool {n k t : ℕ} (hk : k≤2^t) :
    SmallSeedPool (IncidenceClass n k) 1 t :=
  small_pool_of_one_sided_fibers (incidence_one_sided_fibers hk)

/-- The obstruction class has linear ordinary sample compression despite
requiring exponentially large signed-meet embedding dimension. -/
theorem incidence_compressible {n k d : ℕ} (hk : k≤2^d) (hd : 0<d) :
    Compressible (IncidenceClass n k) (15*d) := by
  have h := compressible_of_one_sided_fibers (incidence_one_sided_fibers (n:=n) hk)
  exact compressible_mono h (by omega)

/-- Linear compression does not imply any bounded-number linear-dimensional
ambient signed-meet cover, even within the explicit incidence families. -/
theorem incidence_linear_separation (C : ℕ) :
    ∃ d : ℕ, ∀ M : ℕ, ∃ n k : ℕ,
      VCAtMost (IncidenceClass n k) d ∧ Compressible (IncidenceClass n k) (15*d) ∧
      ¬ ∃ m : ℕ,m≤M ∧ ∃ (G : Fin m → Set (IncDomain n k → Bool))
        (b : Fin m → IncDomain n k → Bool),
        (∀ i,SignedMeetClosed (G i) (b i)) ∧ (∀ i,VCAtMost (G i) (C*d)) ∧
        IncidenceClass n k⊆⋃ i,G i := by
  obtain ⟨d,hd,h⟩ := no_linear_ambient_signedMeet_cover C
  refine ⟨d,fun M => ?_⟩
  obtain ⟨n,k,hk,hvc,hn⟩ := h M
  exact ⟨n,k,hvc,incidence_compressible hk hd,hn⟩

#print axioms incidence_linear_separation
#print axioms small_pool_of_one_sided_fibers
#print axioms compressible_of_one_sided_fibers
#print axioms incidence_small_seed_pool
#print axioms incidence_compressible
end SampleCompression.SeedResearch
