import SampleCompressionDualFrequency

/-! SC06-E: weak-trace construction is invariant under pulling a concept
class back along a map of domains. Replicating coordinates cannot by
itself make the candidate-pool problem harder. This permits collapsing
arbitrarily large groups of identical sample columns. -/
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

def PullbackClass (G : Set (Y → Bool)) (pi : X → Y) : Set (X → Bool) :=
  {h | ∃ g ∈ G, h = g ∘ pi}

noncomputable def projectSample (pi : X → Y) (S : Sample X) : Sample Y :=
  by classical exact S.image (fun p => (pi p.1,p.2))

lemma project_trace_iff (pi : X → Y) (K : Sample X) {f g : Y → Bool} :
    correctPoints (f ∘ pi) K = correctPoints (g ∘ pi) K ↔
      correctPoints f (projectSample pi K) = correctPoints g (projectSample pi K) := by
  classical
  constructor
  · intro he
    apply trace_agree_of_point_agree
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact trace_eq_label (X := X) (f := f ∘ pi) (g := g ∘ pi) he hq
  · intro he
    apply trace_agree_of_point_agree
    intro p hp
    exact trace_eq_label (X := Y) (f := f) (g := g) he (Finset.mem_image.mpr ⟨p,hp,rfl⟩ :
      (pi p.1,p.2) ∈ projectSample pi K)

lemma project_realizable (pi : X → Y) {G : Set (Y → Bool)} {S : Sample X}
    (hS : Realizable (PullbackClass G pi) S) :
    Realizable G (projectSample pi S) := by
  classical
  obtain ⟨h,⟨g,hg,rfl⟩,hfit⟩ := hS
  refine ⟨g,hg,?_⟩
  intro y b hp
  obtain ⟨p,hpS,he⟩ := Finset.mem_image.mp hp
  have hf := hfit p.1 p.2 hpS
  exact (congrArg (fun q : Y×Bool => g q.1) he).symm.trans (hf.trans (congrArg Prod.snd he))

lemma lift_projected_key (pi : X → Y) (S : Sample X) (J : Sample Y)
    (hJ : J ⊆ projectSample pi S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ J.card ∧ projectSample pi K = J := by
  classical
  have chooseP (p : ↥J) : ∃ q ∈ S, (pi q.1,q.2) = p.val := Finset.mem_image.mp (hJ p.property)
  choose f hf hfe using chooseP
  let K := J.attach.image f
  refine ⟨K,?_,Finset.card_image_le.trans_eq Finset.card_attach,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact hf q
  · ext p
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hp
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
      exact he ▸ ((hfe a).symm ▸ a.property)
    · intro hp
      let a : ↥J := ⟨p,hp⟩
      exact Finset.mem_image.mpr ⟨f a,Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩,hfe a⟩

/-- A property quantified over every fixed proper representative system.
It is stronger than just the existence of a lucky selector. -/
def RobustWeakTrace (H : Set (X → Bool)) (r : ℕ) : Prop :=
  ∀ pool : Sample X → Finset (X → Bool), IsTraceSystem H pool →
    ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ WeakLaw (pool K) S

/-- Pullbacks preserve robust weak trace budgets with no increase. The
decoder's original domain and the set of duplicated coordinates can be
arbitrarily large. -/
theorem robust_weak_trace_pullback {G : Set (Y → Bool)} {r : ℕ}
    (hG : RobustWeakTrace G r) (pi : X → Y) :
    RobustWeakTrace (PullbackClass G pi) r := by
  classical
  intro pool hpool S hS
  let T := projectSample pi S
  have hT : Realizable G T := project_realizable pi hS
  let key (J : Sample Y) : Sample X :=
    if hJ : J ⊆ T then Classical.choose (lift_projected_key pi S J hJ) else ∅
  have hkey (J : Sample Y) (hJ : J ⊆ T) :
      key J ⊆ S ∧ (key J).card ≤ J.card ∧ projectSample pi (key J) = J := by
    simpa only [key,dite_eq_left hJ] using Classical.choose_spec (lift_projected_key pi S J hJ)
  let inv (h : X → Bool) : Y → Bool :=
    if hh : h ∈ PullbackClass G pi then Classical.choose hh else fun _ => false
  have hinv {h : X → Bool} (hh : h ∈ PullbackClass G pi) :
      inv h ∈ G ∧ h = inv h ∘ pi := by
    simpa only [inv,dite_eq_left hh] using Classical.choose_spec hh
  let poolY (J : Sample Y) : Finset (Y → Bool) :=
    if J ⊆ T then (pool (key J)).image inv else tracePool G J
  have hpoolY : IsTraceSystem G poolY := by
    intro J
    by_cases hJ : J ⊆ T
    · have hePool : poolY J = (pool (key J)).image inv := by simp [poolY,hJ]
      rw [hePool]
      have hproj := (hkey J hJ).2.2
      refine ⟨?_,?_,?_⟩
      · intro g hg
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
        exact (hinv ((hpool (key J)).1 hf)).1
      · intro g hg
        have hg' : g ∘ pi ∈ PullbackClass G pi := ⟨g,hg,rfl⟩
        obtain ⟨f,hf,htrace⟩ := (hpool (key J)).2.1 (g ∘ pi) hg'
        have hfi := (hinv ((hpool (key J)).1 hf)).2
        have htrace' : correctPoints (inv f ∘ pi) (key J) = correctPoints (g ∘ pi) (key J) := by
          rw [← hfi]
          exact htrace
        refine ⟨inv f,Finset.mem_image.mpr ⟨f,hf,rfl⟩,?_⟩
        have hp := (project_trace_iff pi (key J)).mp htrace'
        rw [hproj] at hp
        exact hp
      · intro a ha b hb he
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hb
        have hf' := (hinv ((hpool (key J)).1 hf)).2
        have hg' := (hinv ((hpool (key J)).1 hg)).2
        have he' : correctPoints (inv f) (projectSample pi (key J)) =
            correctPoints (inv g) (projectSample pi (key J)) := by rw [hproj]; exact he
        have hh := (project_trace_iff pi (key J)).mpr he'
        rw [← hf',← hg'] at hh
        exact congrArg inv ((hpool (key J)).2.2 hf hg hh)
    · simpa [poolY,hJ] using tracePool_is_system G J
  obtain ⟨J,hJ,hJc,hlaw⟩ := hG poolY hpoolY T hT
  let K := key J
  have hK := hkey J hJ
  have hpoolEq : poolY J = (pool K).image inv := by simp [poolY,hJ,K]
  obtain ⟨w,hw,hwp⟩ := hlaw
  let wX (f : X → Bool) := w (inv f)
  have hInj : Set.InjOn inv (↑(pool K) : Set (X → Bool)) := by
    intro f hf g hg he
    exact ((hinv ((hpool K).1 hf)).2).trans (by rw [he]; exact (hinv ((hpool K).1 hg)).2.symm)
  have hsum : (∑ f ∈ pool K, wX f) = ∑ g ∈ poolY J, w g := by
    rw [hpoolEq,Finset.sum_image hInj]
  refine ⟨K,hK.1,hK.2.1.trans hJc,⟨wX,?_,?_⟩⟩
  · rw [hsum]
    exact hw
  · intro p hp
    let q : Y×Bool := (pi p.1,p.2)
    have hq : q ∈ T := Finset.mem_image.mpr ⟨p,hp,rfl⟩
    have he : ((pool K).filter (fun f => f p.1 = p.2)).image inv =
        (poolY J).filter (fun g => g q.1 = q.2) := by
      rw [hpoolEq]
      ext g
      constructor
      · intro hg
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hfP,hfp⟩ := Finset.mem_filter.mp hf
        have hfi := (hinv ((hpool K).1 hfP)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f,hfP,rfl⟩,(congrArg (fun h => h p.1) hfi).symm.trans hfp⟩
      · intro hg
        obtain ⟨hgP,hgq⟩ := Finset.mem_filter.mp hg
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hgP
        have hfi := (hinv ((hpool K).1 hf)).2
        exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,(congrArg (fun h => h p.1) hfi).trans hgq⟩,rfl⟩
    have hsum' : (∑ f ∈ (pool K).filter (fun f => f p.1 = p.2), wX f) =
        ∑ g ∈ (poolY J).filter (fun g => g q.1 = q.2),w g := by
      rw [← he,Finset.sum_image (hInj.mono (by intro g hg; exact (Finset.mem_filter.mp hg).1))]
    rw [hsum,hsum']
    exact hwp q hq

/-- In particular arbitrary coordinate replication of a bounded-support
class preserves its 4d robust weak-trace bound. -/
theorem replicated_smallSupport_weak_trace (d : ℕ) (pi : X → Y) :
    RobustWeakTrace (PullbackClass (SampleCompression.DimensionHalving.SmallSupport Y d) pi) (4*d) :=
  robust_weak_trace_pullback (fun _ hp _ hs => smallSupport_weak_trace d hp hs) pi

#print axioms robust_weak_trace_pullback
#print axioms replicated_smallSupport_weak_trace
end SampleCompression.SeedResearch

