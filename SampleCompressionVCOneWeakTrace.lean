import SampleCompressionTraceSelector
import SampleCompressionVCOne

/-! A genuine construction for VC dimension at most one, using the laminar
structure of deviations. This is a sanity check for the weak-trace approach:
at most four seed points are sufficient for every fixed trace system. -/
namespace SampleCompression.SeedResearch
open SampleCompression.VCOne
universe u
variable {X : Type u}

lemma weakLaw_of_subpool {C P : Finset (X → Bool)} {S : Sample X}
    (hPC : P ⊆ C) (hp : P.Nonempty)
    (hgood : ∀ p ∈ S, 3*P.card ≤ 4*(P.filter (fun g => g p.1 = p.2)).card) :
    WeakLaw C S := by
  classical
  let w (g : X → Bool) : ℕ := if g ∈ P then 1 else 0
  have hsum (D : Finset (X → Bool)) : (∑ g ∈ D, w g) = (D ∩ P).card := by
    simp [w]
  refine ⟨w,?_,?_⟩
  · rw [hsum,Finset.inter_eq_right.mpr hPC]
    exact Finset.card_pos.mpr hp
  · intro p hps
    rw [hsum,hsum,Finset.inter_eq_right.mpr hPC]
    have he : (C.filter fun g => g p.1 = p.2) ∩ P = P.filter fun g => g p.1 = p.2 := by
      ext g
      simp only [Finset.mem_inter,Finset.mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hPC h.1,h.2⟩,h.1⟩⟩
    rw [he]
    exact hgood p hps

lemma weakLaw_of_fitting_row {C : Finset (X → Bool)} {S : Sample X}
    {g : X → Bool} (hg : g ∈ C) (hf : Fits g S) : WeakLaw C S := by
  classical
  apply weakLaw_of_subpool (P := {g}) (Finset.singleton_subset_iff.mpr hg) (by simp)
  intro p hp
  have he : ({g} : Finset (X → Bool)).filter (fun f => f p.1 = p.2) = {g} := by
    apply Finset.filter_eq_self.mpr
    intro f hfmem
    rw [Finset.mem_singleton.mp hfmem]
    exact hf p.1 p.2 hp
  rw [he]
  simp

lemma trace_fit_transfer {K T : Sample X} {f g : X → Bool}
    (he : correctPoints f K = correctPoints g K) (hTK : T ⊆ K) (hf : Fits g T) :
    Fits f T := by
  classical
  intro x y hp
  have hmem : (x,y) ∈ correctPoints g K := Finset.mem_filter.mpr ⟨hTK hp,hf x y hp⟩
  rw [← he] at hmem
  exact (Finset.mem_filter.mp hmem).2

lemma trace_mistake_transfer {K : Sample X} {p : X × Bool} {f g : X → Bool}
    (he : correctPoints f K = correctPoints g K) (hp : p ∈ K) (hg : g p.1 ≠ p.2) :
    f p.1 ≠ p.2 := by
  classical
  intro hf
  have hm : p ∈ correctPoints f K := Finset.mem_filter.mpr ⟨hp,hf⟩
  rw [he] at hm
  exact hg (Finset.mem_filter.mp hm).2

theorem vcOne_weak_trace [Fintype X] {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} {S : Sample X}
    (hd : VCAtMost H 1) (hpool : IsTraceSystem H pool) (hS : Realizable H S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 4 ∧ WeakLaw (pool K) S := by
  classical
  obtain ⟨target,ht,htfit⟩ := hS
  let D (p : X × Bool) : Finset (X → Bool) :=
    Finset.univ.filter (fun g => g ∈ H ∧ g p.1 ≠ p.2)
  let F := S.image D
  let M := F.filter (fun B => B.Nonempty ∧ ∀ C ∈ F, B ⊆ C → C = B)
  have cover (p : X × Bool) (hp : p ∈ S) (hn : (D p).Nonempty) :
      ∃ B ∈ M, D p ⊆ B := by
    let G := F.filter (fun B => D p ⊆ B)
    have hG : G.Nonempty := ⟨D p,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,Finset.Subset.rfl⟩⟩
    obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image G Finset.card hG
    obtain ⟨hBF,hBD⟩ := Finset.mem_filter.mp hB
    refine ⟨B,Finset.mem_filter.mpr ⟨hBF,hn.mono hBD,?_⟩,hBD⟩
    intro C hCF hBC
    have hCG : C ∈ G := Finset.mem_filter.mpr ⟨hCF,hBD.trans hBC⟩
    exact (Finset.eq_of_subset_of_card_le hBC (hmax C hCG)).symm
  have lam (p q : X × Bool) (hp : p ∈ S) (hq : q ∈ S) {g : X → Bool}
      (hgp : g ∈ D p) (hgq : g ∈ D q) : D p ⊆ D q ∨ D q ⊆ D p := by
    obtain ⟨_,hgH,hgp'⟩ := Finset.mem_filter.mp hgp
    obtain ⟨_,_,hgq'⟩ := Finset.mem_filter.mp hgq
    have hpb : target p.1 = p.2 := htfit p.1 p.2 hp
    have hqb : target q.1 = q.2 := htfit q.1 q.2 hq
    have hgp'' : g p.1 ≠ target p.1 := hpb.symm ▸ hgp'
    have hgq'' : g q.1 ≠ target q.1 := hqb.symm ▸ hgq'
    rcases comparable hd ht hgH hgp'' hgq'' with h | h
    · left
      intro f hf
      obtain ⟨_,hfH,hfp⟩ := Finset.mem_filter.mp hf
      have hqf := h ⟨hfH,hpb.symm ▸ hfp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfH,hqb ▸ hqf.2⟩
    · right
      intro f hf
      obtain ⟨_,hfH,hfq⟩ := Finset.mem_filter.mp hf
      have hpf := h ⟨hfH,hqb.symm ▸ hfq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfH,hpb ▸ hpf.2⟩
  have maxeq {B C : Finset (X → Bool)} (hB : B ∈ M) (hC : C ∈ M)
      {g : X → Bool} (hgB : g ∈ B) (hgC : g ∈ C) : B = C := by
    obtain ⟨hBF,_,hBmax⟩ := Finset.mem_filter.mp hB
    obtain ⟨hCF,_,hCmax⟩ := Finset.mem_filter.mp hC
    obtain ⟨p,hp,hpD⟩ := Finset.mem_image.mp hBF
    obtain ⟨q,hq,hqD⟩ := Finset.mem_image.mp hCF
    have hgD1 : g ∈ D p := by simpa only [hpD] using hgB
    have hgD2 : g ∈ D q := by simpa only [hqD] using hgC
    rcases lam p q hp hq hgD1 hgD2 with he | he
    · exact (hBmax C hCF (by simpa only [hpD,hqD] using he)).symm
    · exact hCmax B hBF (by simpa only [hpD,hqD] using he)
  have idxExists (B : ↥M) : ∃ p ∈ S, D p = B.val :=
    Finset.mem_image.mp (Finset.mem_filter.mp B.property).1
  let idx (B : ↥M) := Classical.choose (idxExists B)
  have idxS (B : ↥M) : idx B ∈ S := (Classical.choose_spec (idxExists B)).1
  have idxD (B : ↥M) : D (idx B) = B.val := (Classical.choose_spec (idxExists B)).2
  by_cases hsmall : M.card ≤ 3
  · let N := M.attach.image idx
    let K := N
    have hNS : N ⊆ S := by
      intro p hp
      obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hp
      exact idxS B
    have hKS : K ⊆ S := hNS
    have hNc : N.card ≤ 3 := Finset.card_image_le.trans (by simpa using hsmall)
    have hKc : K.card ≤ 4 := by dsimp [K]; omega
    obtain ⟨f,hf,he⟩ := (hpool K).2.1 target ht
    have hfH := (hpool K).1 hf
    have hfK : Fits f K := trace_fit_transfer he Finset.Subset.rfl (fun x y hp => htfit x y (hKS hp))
    refine ⟨K,hKS,hKc,weakLaw_of_fitting_row hf ?_⟩
    intro x y hp
    by_contra hne
    have hD : f ∈ D (x,y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfH,hne⟩
    obtain ⟨B,hB,hDB⟩ := cover (x,y) hp ⟨f,hD⟩
    let B' : ↥M := ⟨B,hB⟩
    have hidxN : idx B' ∈ N := Finset.mem_image.mpr ⟨B',Finset.mem_attach _ _,rfl⟩
    have hfB : f ∈ D (idx B') := by rw [idxD]; exact hDB hD
    exact (Finset.mem_filter.mp hfB).2.2
      (hfK (idx B').1 (idx B').2 hidxN)
  · obtain ⟨E,hE,hEc⟩ := Finset.exists_subset_card_eq (show 4 ≤ M.card by omega)
    let e : ↥E ↪ ↥M := ⟨fun B => ⟨B.val,hE B.property⟩,fun B C hh => Subtype.ext (congrArg (fun A : ↥M => A.val) hh)⟩
    let N := E.attach.image (fun B => idx (e B))
    let K := N
    have hNS : N ⊆ S := by
      intro p hp
      obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hp
      exact idxS (e B)
    have hKS : K ⊆ S := hNS
    have hNc : N.card ≤ 4 := Finset.card_image_le.trans (by simpa using hEc.le)
    have hKc : K.card ≤ 4 := by dsimp [K]; omega
    have make (B : ↥E) : ∃ f ∈ pool K, f ∈ B.val := by
      have hB : B.val ∈ M := hE B.property
      obtain ⟨g,hgB⟩ := (Finset.mem_filter.mp hB).2.1
      have hgD : g ∈ D (idx (e B)) := by rw [idxD]; exact hgB
      obtain ⟨_,hgH,hgn⟩ := Finset.mem_filter.mp hgD
      obtain ⟨f,hf,he⟩ := (hpool K).2.1 g hgH
      have hfH := (hpool K).1 hf
      have hnK : idx (e B) ∈ K := Finset.mem_image.mpr ⟨B,Finset.mem_attach _ _,rfl⟩
      have hfn := trace_mistake_transfer he hnK hgn
      have hfD : f ∈ D (idx (e B)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfH,hfn⟩
      rw [idxD] at hfD
      exact ⟨f,hf,hfD⟩
    choose f hf hfB using make
    let P := E.attach.image f
    have hPC : P ⊆ pool K := by
      intro g hg
      obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hg
      exact hf B
    have hfinj : Set.InjOn f (↑E.attach : Set ↥E) := by
      intro B _ C _ he
      exact Subtype.ext (maxeq (hE B.property) (hE C.property) (hfB B) (he.symm ▸ hfB C))
    have hPc : P.card = 4 := by
      rw [Finset.card_image_of_injOn hfinj,Finset.card_attach,hEc]
    have hPn : P.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨K,hKS,hKc,weakLaw_of_subpool hPC hPn ?_⟩
    intro p hp
    have hbad : (P.filter (fun g => g p.1 ≠ p.2)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro g hg j hj
      obtain ⟨hgP,hgn⟩ := Finset.mem_filter.mp hg
      obtain ⟨hjP,hjn⟩ := Finset.mem_filter.mp hj
      obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hgP
      obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hjP
      have hB : B.val ∈ M := hE B.property
      have hC : C.val ∈ M := hE C.property
      have fwrong (A : ↥E) (hn : f A p.1 ≠ p.2) : f A ∈ D p := by
        have hA : f A ∈ D (idx (e A)) := by rw [idxD]; exact hfB A
        obtain ⟨_,hfH,_⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfH,hn⟩
      have hgD := fwrong B hgn
      have hjD := fwrong C hjn
      obtain ⟨A,hA,hDA⟩ := cover p hp ⟨f B,hgD⟩
      have heB := maxeq hB hA (hfB B) (hDA hgD)
      have heC := maxeq hC hA (hfB C) (hDA hjD)
      exact congrArg f (Subtype.ext (heB.trans heC.symm))
    have hsum : (P.filter (fun g => g p.1 = p.2)).card + (P.filter (fun g => g p.1 ≠ p.2)).card = P.card :=
      Finset.card_filter_add_card_filter_not (s := P) (fun g => g p.1 = p.2)
    omega

#print axioms vcOne_weak_trace
end SampleCompression.SeedResearch

