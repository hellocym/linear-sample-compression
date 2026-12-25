import SampleCompressionPairOverlap

/-! Classes whose distinct positive supports intersect in at most r points
have VC dimension at most r+1. For r=1 this includes line-incidence classes
with unbounded row sizes. Approximate blockers give a 28-point common seed. -/
namespace SampleCompression.SeedResearch
open SampleCompression.DimensionHalving
universe u
variable {X : Type u}

def PairSupportBound (H : Set (X → Bool)) (r : ℕ) : Prop :=
  ∀ g∈H, ∀ f∈H, g≠f → ∀ B : Finset X,
    (∀ x∈B, g x=true ∧ f x=true) → B.card≤r

theorem pairSupport_vc {H : Set (X → Bool)} {r : ℕ} (hb : PairSupportBound H r) :
    VCAtMost H (r+1) := by
  classical
  intro A hA
  by_contra hbad
  have hpos : 0<A.card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨g,hg,hgt⟩ := hA (fun _ => true)
  obtain ⟨f,hf,hft⟩ := hA (fun y => decide (y≠x))
  have hne : g≠f := by
    intro he
    have h1 := hgt x hx
    have h2 := hft x hx
    rw [he] at h1
    simp at h2
    rw [h1] at h2
    contradiction
  have hc := hb g hg f hf hne (A.erase x) (by
    intro y hy
    obtain ⟨hyx,hyA⟩ := Finset.mem_erase.mp hy
    exact ⟨hgt y hyA,(hft y hyA).trans (decide_eq_true hyx)⟩)
  rw [Finset.card_erase_of_mem hx] at hc
  omega

/-- The positive labels already retained consume part of the intersection
budget. If there are more than r positives, r+1 identify the target. -/
theorem proper_subseed_pairSupport {H : Set (X → Bool)} {S : Sample X}
    {r : ℕ} (hb : PairSupportBound H r) (hs : Realizable H S)
    (A : Sample X → X → Bool) (hA : ∀ K⊆S, A K∈H ∧ Fits (A K) K) :
    ∃ K : Sample X, K⊆S ∧ K.card≤7+21*r ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hs
  let P := positives S
  have hP : P⊆S := Finset.filter_subset _ _
  have hinj : Set.InjOn Prod.fst (↑S : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    have h1 := htfit p.1 p.2 hp
    have h2 := htfit q.1 q.2 hq
    exact h1.symm.trans (he.symm ▸ h2)
  by_cases hPc : P.card≤r
  · have hover : ∀ g∈H, ∀ f∈H, g≠f → Fits g P → Fits f P →
        (pairOverlap g f S).card≤r-P.card := by
      intro g hg f hf hne hgP hfP
      let E := pairOverlap g f S
      have hES : E⊆S := by
        intro p hp
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1
      have hPE : P ∪ E ⊆ S := Finset.union_subset hP hES
      have hdis : Disjoint P E := by
        apply Finset.disjoint_left.mpr
        intro p hp he
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2 (hgP p.1 p.2 hp).symm
      have htrue : ∀ x∈(P ∪ E).image Prod.fst, g x=true ∧ f x=true := by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        rcases Finset.mem_union.mp hp with hp | hp
        · have hptrue := (Finset.mem_filter.mp hp).2
          exact ⟨(hgP p.1 p.2 hp).trans hptrue,(hfP p.1 p.2 hp).trans hptrue⟩
        · have ⟨hge,hfe⟩ := Finset.mem_inter.mp hp
          have hgb := (Finset.mem_filter.mp hge).2
          have hfb := (Finset.mem_filter.mp hfe).2
          have hpfalse : p.2=false := by
            cases he : p.2
            · rfl
            · have hpP : p∈P := Finset.mem_filter.mpr ⟨hES hp,he⟩
              exact (hgb (hgP p.1 p.2 hpP).symm).elim
          rw [hpfalse] at hgb hfb
          cases hg' : g p.1 <;> cases hf' : f p.1 <;> simp_all
      have hc := hb g hg f hf hne ((P ∪ E).image Prod.fst) htrue
      rw [Finset.card_image_of_injOn (hinj.mono hPE),Finset.card_union_of_disjoint hdis] at hc
      change E.card≤r-P.card
      omega
    obtain ⟨K,hKS,hKc,hlaw⟩ := proper_subseed_pair_overlap A hP hA hover
    exact ⟨K,hKS,hKc.trans (by omega),hlaw⟩
  · obtain ⟨K,hKP,hKc⟩ := Finset.exists_subset_card_eq (show r+1≤P.card by omega)
    have hKS := hKP.trans hP
    have h := hA K hKS
    have heq : A K=target := by
      by_contra hne
      have hc := hb (A K) h.1 target ht hne (K.image Prod.fst) (by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        have hpt := (Finset.mem_filter.mp (hKP hp)).2
        exact ⟨(h.2 p.1 p.2 hp).trans hpt,(htfit p.1 p.2 (hKS hp)).trans hpt⟩)
      rw [Finset.card_image_of_injOn (hinj.mono hKS),hKc] at hc
      omega
    refine ⟨K,hKS,by omega,weakLaw_of_fitting_row (g:=A K) ?_ ?_⟩
    · exact mem_subseedPool_iff.mpr ⟨K,Finset.Subset.rfl,Finset.mem_singleton_self _⟩
    · rw [heq]
      exact htfit

theorem lineLike_proper_subseed {H : Set (X → Bool)} {S : Sample X}
    (hb : PairSupportBound H 1) (hs : Realizable H S)
    (A : Sample X → X → Bool) (hA : ∀ K⊆S, A K∈H ∧ Fits (A K) K) :
    VCAtMost H 2 ∧ ∃ K : Sample X, K⊆S ∧ K.card≤28 ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S :=
  ⟨pairSupport_vc hb,proper_subseed_pairSupport hb hs A hA⟩

#print axioms pairSupport_vc
#print axioms proper_subseed_pairSupport
#print axioms lineLike_proper_subseed
end SampleCompression.SeedResearch
