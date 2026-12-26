import SampleCompressionExchangePairStar

/-! Each node admits new row weights, chosen independently.
Deleting any point of a minimum-weight state must at least double its mass. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

open Compactness

section Finite
variable [Fintype X]

noncomputable def mass (H : Set (X → Bool)) (w : (X → Bool) → ℕ) (T : Sample X) :=
  ∑ g ∈ (version H T).toFinset, w g

lemma mass_insert (H : Set (X → Bool)) (w : (X → Bool) → ℕ) (V : Sample X) (z : X) :
    mass H w (insert (z,false) V) + mass H w (insert (z,true) V) = mass H w V := by
  let S (b) := (version H (insert (z,b) V)).toFinset
  have un : S false ∪ S true = (version H V).toFinset := by
    ext g
    simp only [S,Finset.mem_union,Set.mem_toFinset,version_insert,Set.mem_ofPred_eq]
    cases g z <;> simp
  have ds : Disjoint (S false) (S true) := by
    apply Finset.disjoint_left.mpr
    intro g hg he
    simp only [S,Set.mem_toFinset,version_insert,Set.mem_ofPred_eq] at hg he
    exact Bool.false_ne_true (hg.2.symm.trans he.2)
  rw [mass,mass,mass,← un,Finset.sum_union ds]

def TestNode (H : Set (X → Bool)) (n : ℕ) (P : Set (X → Bool) → Prop) :=
  ∀ w : (X → Bool) → ℕ, ∃ V : Sample X, Legal H n V ∧
    (∀ p ∈ V, 2*mass H w V ≤ mass H w (V.erase p)) ∧
    (∀ p ∈ V, P (version H {p})) ∧
    ∃ z, Fresh V z ∧ ∀ b : Bool, Realizable H (insert (z,b) V) ∧
      (∀ p ∈ V, mass H w V ≤ mass H w (swapIn V p z b)) ∧ P (version H {(z,b)})

def Tests : ℕ → Set (X → Bool) → Prop
  | 0, H => TestNode H 0 (fun _ => True)
  | n+1, H => TestNode H (n+1) (Tests n)

theorem Core.test_node {P : Set (X → Bool) → Prop} (h : Core H k F)
    (next : ∀ T ∈ F, ∀ p ∈ T, P (version H {p})) (zero : k = 0 → ∀ J, P J) :
    TestNode H k P := by
  intro w
  obtain ⟨T,ht,hm⟩ := Finset.exists_min_image F (mass H w) h.nonempty
  obtain ⟨z,hz,mv⟩ := h.move _ ht
  refine ⟨T,h.legal _ ht,?_,next _ ht,z,hz,fun b =>
    ⟨(mv b).1,fun p hp => hm _ ((mv b).2 p hp),?_⟩⟩
  · intro p hp
    rw [two_mul,← mass_insert H w (T.erase p) z]
    exact Nat.add_le_add (hm _ ((mv false).2 p hp)) (hm _ ((mv true).2 p hp))
  by_cases pos : k = 0
  · exact zero pos _
  have eq := (h.legal _ ht).2
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  exact next _ ((mv b).2 _ hp) _ (Finset.mem_insert_self _ _)

theorem Core.tests (h : Core H k F) : Tests k H := by
  induction k generalizing H F with
  | zero => exact h.test_node (P := fun _ => True) (by simp) (by simp)
  | succ k ih =>
    refine h.test_node (P := Tests k) ?_ (by simp)
    intro T ht p hp
    have ch := version_core h ht (Finset.singleton_subset_iff.mpr hp)
    rw [Finset.card_singleton,Nat.add_sub_cancel] at ch
    exact ih ch

theorem weight_bound (w : (X → Bool) → ℕ)
    (hw : ∀ V, Legal H k V → ∃ p ∈ V, mass H w (V.erase p) < 2*mass H w V) :
    Compressible H k := by
  apply compress
  intro F h
  obtain ⟨V,hv,le,_⟩ := h.test_node (P := fun _ => True) (by simp) (by simp) w
  obtain ⟨p,hp,lt⟩ := hw _ hv
  exact lt.not_ge (le _ hp)

end Finite

theorem tests_of_failure (h : ¬ Compressible H k) :
    ∃ Y : Finset X, Tests k (Restrict H Y) := by
  obtain ⟨Y,F,hf,_⟩ := witness h
  exact ⟨Y,hf.tests⟩

#print axioms tests_of_failure
#print axioms weight_bound

end SampleCompression.SeedResearch.Exchange
