import SampleCompressionSparseTrace
import SampleCompressionCertifiedStarObstruction

/-! SC06-E: a dual-frequency construction. In contrast to bounded individual
error-set size, a baseline can disagree with arbitrarily many coordinates
of one hypothesis, provided at each coordinate only a few traces disagree. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

noncomputable def deviatingTraces (C : Finset (X → Bool)) (base : X → Bool) (x : X) :
    Finset (X → Bool) := by classical exact C.filter (fun g => g x ≠ base x)

/-- A single label disagreeing with the baseline cuts the version space down
to at most q full-sample traces. If no such label occurs, every point
has at most q bad traces directly. -/
theorem weak_trace_of_dual_frequency {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} {S : Sample X} {q : ℕ}
    (hpool : IsTraceSystem H pool) (hS : Realizable H S) (hq : 0 < q)
    (base : X → Bool)
    (hfreq : ∀ p ∈ S, (deviatingTraces (pool S) base p.1).card ≤ q) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 1+4*q ∧ WeakLaw (pool K) S := by
  classical
  by_cases hdev : ∃ p ∈ S, p.2 ≠ base p.1
  · obtain ⟨p,hp,hpne⟩ := hdev
    let K0 : Sample X := {p}
    have hK0 : K0 ⊆ S := Finset.singleton_subset_iff.mpr hp
    have hbad (z : X × Bool) (_ : z ∈ S) : (badTraces (pool S) K0 z).card ≤ q := by
      apply le_trans _ (hfreq p hp)
      apply Finset.card_le_card
      intro g hg
      obtain ⟨hgS,hgf,_⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨hgS,(hgf p.1 p.2 (Finset.mem_singleton_self p)) ▸ hpne⟩
    obtain ⟨K,hK,hKc,hlaw⟩ := weak_trace_of_sparse_error_traces hpool hS hK0 hq hbad
    exact ⟨K,hK,by simpa [K0] using hKc,hlaw⟩
  · have hbad (p : X × Bool) (hp : p ∈ S) : (badTraces (pool S) ∅ p).card ≤ q := by
      apply le_trans _ (hfreq p hp)
      apply Finset.card_le_card
      intro g hg
      obtain ⟨hgS,_,hgn⟩ := Finset.mem_filter.mp hg
      have he : p.2 = base p.1 := by
        by_contra hn
        exact hdev ⟨p,hp,hn⟩
      exact Finset.mem_filter.mpr ⟨hgS,he ▸ hgn⟩
    obtain ⟨K,hK,hKc,hlaw⟩ := weak_trace_of_sparse_error_traces hpool hS (Finset.empty_subset _) hq hbad
    exact ⟨K,hK,hKc.trans (by simp),hlaw⟩

variable {V : Type u} [DecidableEq V]

lemma star_class_positive_frequency {C : Finset (V×V → Bool)}
    (hC : (↑C : Set (V×V → Bool)) ⊆ StarClass V) (x : V×V) :
    (deviatingTraces C (fun _ => false) x).card ≤ 2 := by
  classical
  have hsub : deviatingTraces C (fun _ => false) x ⊆
      ({graphStar x.1,graphStar x.2} : Finset (V×V → Bool)) := by
    intro g hg
    obtain ⟨hgC,hgne⟩ := Finset.mem_filter.mp hg
    rcases hC hgC with he | ⟨v,he⟩
    · exact (hgne (by rw [he])).elim
    · have ht : g x = true := by cases h : g x <;> simp_all
      rw [he,graphStar_true] at ht
      rcases ht with ht | ht
      · subst v
        simp [he]
      · subst v
        simp [he]
  exact (Finset.card_le_card hsub).trans (by
    calc
      ({graphStar x.1,graphStar x.2} : Finset (V×V → Bool)).card ≤
        ({graphStar x.2} : Finset (V×V → Bool)).card+1 := Finset.card_insert_le _ _
      _ = 2 := by simp)

/-- The same star family refuting exact block certificates admits a nine-point
weak trace seed for every sample and every fixed trace system, with no
dependence on the number of graph vertices. -/
theorem starClass_weak_trace {pool : Sample (V×V) → Finset (V×V → Bool)}
    (hpool : IsTraceSystem (StarClass V) pool) {S : Sample (V×V)}
    (hS : Realizable (StarClass V) S) :
    ∃ K : Sample (V×V), K ⊆ S ∧ K.card ≤ 9 ∧ WeakLaw (pool K) S := by
  classical
  exact weak_trace_of_dual_frequency hpool hS (show 0 < 2 by decide)
    (fun _ => false) (fun p _ => star_class_positive_frequency (hpool S).1 p.1)

#print axioms weak_trace_of_dual_frequency
#print axioms starClass_weak_trace
end SampleCompression.SeedResearch

