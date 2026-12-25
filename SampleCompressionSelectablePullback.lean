import SampleCompressionIrredundantTrace

/-! SC06-E: duplicate-column elimination also preserves the original
existential fixed-selector target, not just the stronger robust target. -/
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

def SelectableWeakTrace (H : Set (X → Bool)) (r : ℕ) : Prop :=
  ∃ pool : Sample X → Finset (X → Bool), IsTraceSystem H pool ∧
    ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ WeakLaw (pool K) S

theorem selectable_weak_trace_pullback {G : Set (Y → Bool)} {r : ℕ}
    (hG : SelectableWeakTrace G r) (pi : X → Y) :
    SelectableWeakTrace (PullbackClass G pi) r := by
  classical
  obtain ⟨pool,hpool,hweak⟩ := hG
  let lift (g : Y → Bool) : X → Bool := g ∘ pi
  let poolX (K : Sample X) := (pool (projectSample pi K)).image lift
  have hpoolX : IsTraceSystem (PullbackClass G pi) poolX := by
    intro K
    let J := projectSample pi K
    refine ⟨?_,?_,?_⟩
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      exact ⟨g,(hpool J).1 hg,rfl⟩
    · rintro f ⟨g,hg,rfl⟩
      obtain ⟨a,ha,he⟩ := (hpool J).2.1 g hg
      exact ⟨lift a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,(project_trace_iff pi K).mpr he⟩
    · intro a ha b hb he
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
      exact congrArg lift ((hpool J).2.2 hg hf ((project_trace_iff pi K).mp he))
  refine ⟨poolX,hpoolX,?_⟩
  intro S hS
  let T := projectSample pi S
  obtain ⟨J,hJ,hJc,hlaw⟩ := hweak T (project_realizable pi hS)
  obtain ⟨K,hK,hKc,hproj⟩ := lift_projected_key pi S J hJ
  let C := pool J
  have hPX : poolX K = C.image lift := by simp [poolX,hproj,C]
  have hinj : Set.InjOn lift (↑C : Set (Y→Bool)) := by
    intro a ha b hb he
    apply (hpool J).2.2 ha hb
    have hh : correctPoints (a ∘ pi) K = correctPoints (b ∘ pi) K := by rw [show a ∘ pi = b ∘ pi from he]
    have hj := (project_trace_iff pi K).mp hh
    rwa [hproj] at hj
  obtain ⟨w,hw,hwp⟩ := hlaw
  let inv (f : X → Bool) : Y → Bool :=
    if h : ∃ g ∈ C, lift g = f then Classical.choose h else fun _ => false
  have hinv (g : Y→Bool) (hg : g ∈ C) : inv (lift g) = g := by
    have he : ∃ a ∈ C, lift a = lift g := ⟨g,hg,rfl⟩
    have hs := Classical.choose_spec he
    have hh := hinj hs.1 hg hs.2
    simpa only [inv,dite_eq_left he] using hh
  let wX (f : X → Bool) := w (inv f)
  have hsum : (∑ f ∈ poolX K, wX f) = ∑ g ∈ C, w g := by
    rw [hPX,Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro g hg
    change w (inv (lift g)) = w g
    rw [hinv g hg]
  refine ⟨K,hK,hKc.trans hJc,⟨wX,by rw [hsum]; exact hw,?_⟩⟩
  intro p hp
  let q : Y×Bool := (pi p.1,p.2)
  have hq : q ∈ T := Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have he : (poolX K).filter (fun f => f p.1 = p.2) =
      (C.filter (fun g => g q.1 = q.2)).image lift := by
    rw [hPX]
    ext f
    constructor
    · intro hf
      obtain ⟨hfP,hfp⟩ := Finset.mem_filter.mp hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hfP
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hfp⟩,rfl⟩
    · intro hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hgC,hgq⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g,hgC,rfl⟩,hgq⟩
  have hsum' : (∑ f ∈ (poolX K).filter (fun f => f p.1 = p.2), wX f) =
      ∑ g ∈ C.filter (fun g => g q.1 = q.2), w g := by
    rw [he,Finset.sum_image (hinj.mono (by intro g hg; exact (Finset.mem_filter.mp hg).1))]
    apply Finset.sum_congr rfl
    intro g hg
    change w (inv (lift g)) = w g
    rw [hinv g (Finset.mem_filter.mp hg).1]
  rw [hsum,hsum']
  exact hwp q hq

def FiniteIrredundantSelectableTrace : Prop :=
  ∃ A : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → IrredundantColumns H → SelectableWeakTrace H (A*d)

theorem selectable_trace_iff_irredundant :
    FiniteSelectableWeakTrace.{u} ↔ FiniteIrredundantSelectableTrace.{u} := by
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨A,fun X hX H d hd0 hd _ => hA X hX H d hd0 hd⟩
  · rintro ⟨A,hA⟩
    refine ⟨A,?_⟩
    intro X hX H d hd0 hd
    have hFinite : Finite (ColumnDomain H) := Finite.of_surjective (columnMap H) (columnMap_surj H)
    have hh := hA (ColumnDomain H) hFinite (ColumnClass H) d hd0 (column_vcAtMost hd) (column_irredundant H)
    have hp := selectable_weak_trace_pullback hh (columnMap H)
    simpa only [column_pullback_eq,SelectableWeakTrace] using hp

theorem linear_of_irredundant_selectable (h : FiniteIrredundantSelectableTrace.{u}) :
    LinearSampleCompression.{u} :=
  linear_of_finite_selectable_trace (selectable_trace_iff_irredundant.mpr h)

#print axioms selectable_weak_trace_pullback
#print axioms selectable_trace_iff_irredundant
#print axioms linear_of_irredundant_selectable
end SampleCompression.SeedResearch

