import SampleCompressionLineLikeLearner
import Mathlib.Combinatorics.SetFamily.DualVC

/-! The exact ensemble/common-seed adapter and the dual VC bound in the
project's sample model. These are the local ingredients for applying the
classical proper-learner boosting/epsilon-approximation route. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

theorem weakLaw_of_indexed_ensemble {C : Finset (X → Bool)} {S : Sample X}
    {n : ℕ} (hn : 0<n) (g : Fin n → X → Bool) (hmem : ∀ i, g i∈C)
    (hgood : ∀ p∈S, 3*n≤4*(Finset.univ.filter (fun i => g i p.1=p.2)).card) :
    WeakLaw C S := by
  classical
  let w (f : X → Bool) := (Finset.univ.filter (fun i => g i=f)).card
  have htotal : (∑ f∈C,w f)=n := by
    have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) C g
    change (∑ f∈C,w f) = (Finset.univ.filter (fun i => g i∈C)).card at hh
    rw [hh]
    have he : Finset.univ.filter (fun i => g i∈C) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => hmem i)
    rw [he,Finset.card_univ,Fintype.card_fin]
  refine ⟨w,by rw [htotal]; exact hn,?_⟩
  intro p hp
  have he : (∑ f∈C.filter (fun f => f p.1=p.2),w f) =
      (Finset.univ.filter (fun i => g i p.1=p.2)).card := by
    have hh := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
      (C.filter (fun f => f p.1=p.2)) g
    change (∑ f∈C.filter (fun f => f p.1=p.2),w f) = _ at hh
    rw [hh]
    congr 1
    ext i
    simp [hmem i]
  rw [htotal,he]
  exact hgood p hp

theorem common_seed_of_ensemble {S : Sample X} (A : Sample X → X → Bool)
    {n s : ℕ} (hn : 0<n) (T : Fin n → Sample X)
    (hT : ∀ i, T i⊆S ∧ (T i).card≤s)
    (hgood : ∀ p∈S, 3*n≤4*(Finset.univ.filter (fun i => A (T i) p.1=p.2)).card) :
    ∃ K : Sample X, K⊆S ∧ K.card≤n*s ∧
      WeakLaw (subseedPool (fun U => {A U}) K) S := by
  classical
  let K := Finset.univ.biUnion T
  have hKS : K⊆S := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (hT i).1 hi
  have hKc : K.card≤n*s := by
    calc
      _ ≤ ∑ i : Fin n, (T i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, s := Finset.sum_le_sum (fun i _ => (hT i).2)
      _ = _ := by simp
  refine ⟨K,hKS,hKc,weakLaw_of_indexed_ensemble hn (fun i => A (T i)) ?_ hgood⟩
  intro i
  apply mem_subseedPool_iff.mpr
  exact ⟨T i,fun p hp => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩,Finset.mem_singleton_self _⟩

noncomputable def lossRows [DecidableEq X] (C : Finset (X → Bool)) (S : Sample X) : Finset (Sample X) :=
  by classical exact C.image (fun g => deviations g S)

theorem lossRows_shatter_card [DecidableEq X] {H : Set (X → Bool)} {S : Sample X}
    {C : Finset (X → Bool)} {d : ℕ} (hd : VCAtMost H d) (hs : Realizable H S)
    (hC : ∀ g∈C, g∈H) (B : Sample X)
    (hB : (lossRows C S).Shatters B) : B.card≤d := by
  classical
  obtain ⟨target,_,htfit⟩ := hs
  obtain ⟨E,hE,hBE⟩ := hB.exists_superset
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hE
  have hBS : B⊆S := hBE.trans (Finset.filter_subset _ _)
  have hinj : Set.InjOn Prod.fst (↑B : Set (X × Bool)) := by
    intro p hp q hq he
    apply Prod.ext he
    have h1 := htfit p.1 p.2 (hBS hp)
    have h2 := htfit q.1 q.2 (hBS hq)
    exact h1.symm.trans (he.symm ▸ h2)
  have hsh : Shatters H (B.image Prod.fst) := by
    intro b
    let U := B.filter (fun p => p.2≠b p.1)
    obtain ⟨D,hD,hDU⟩ := hB (Finset.filter_subset _ _ : U⊆B)
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hD
    change B ∩ deviations f S = U at hDU
    refine ⟨f,hC f hf,?_⟩
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have hiff : p.2≠f p.1 ↔ p.2≠b p.1 := by
      constructor
      · intro hfwrong
        have hh : p ∈ B ∩ deviations f S := Finset.mem_inter.mpr
          ⟨hp,Finset.mem_filter.mpr ⟨hBS hp,hfwrong⟩⟩
        rw [hDU] at hh
        exact (Finset.mem_filter.mp hh).2
      · intro hbwrong
        have hh : p ∈ U := Finset.mem_filter.mpr ⟨hp,hbwrong⟩
        rw [← hDU] at hh
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hh).2).2
    cases h1 : p.2 <;> cases h2 : f p.1 <;> cases h3 : b p.1 <;> simp_all
  have hh := hd _ hsh
  rwa [Finset.card_image_of_injOn hinj] at hh

theorem lossRows_vc [DecidableEq X] {H : Set (X → Bool)} {S : Sample X} {C : Finset (X → Bool)}
    {d : ℕ} (hd : VCAtMost H d) (hs : Realizable H S) (hC : ∀ g∈C, g∈H) :
    (lossRows C S).vcDim≤d := by
  classical
  unfold Finset.vcDim
  apply Finset.sup_le
  intro B hB
  exact lossRows_shatter_card hd hs hC B (Finset.mem_shatterer.mp hB)

theorem lossRows_dual_vc [DecidableEq X] {H : Set (X → Bool)} {S : Sample X} {C : Finset (X → Bool)}
    {d : ℕ} (hd : VCAtMost H d) (hs : Realizable H S) (hC : ∀ g∈C, g∈H) :
    ((lossRows C S).dualFamily S).vcDim≤2^(d+1)-1 := by
  classical
  exact Finset.vcDim_dualFamily_le _ _ (lossRows_vc hd hs hC)

#print axioms weakLaw_of_indexed_ensemble
#print axioms common_seed_of_ensemble
#print axioms lossRows_dual_vc
end SampleCompression.SeedResearch
