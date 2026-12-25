import SampleCompression

/-! Known VC dimension one case. This file uses the existing task definitions.
For a reference construction see Zhou, Rong and Lin (2026), Proposition 14;
this proof chooses an arbitrary baseline in H and uses only inclusion of flip sets.
-/

namespace SampleCompression.VCOne

universe u v
variable {X : Type u} {H : Set (X → Bool)}

def flips (H : Set (X → Bool)) (base : X → Bool) (x : X) :
    Set (X → Bool) := {g | g ∈ H ∧ g x ≠ base x}

lemma bool_other (a b c : Bool) (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma comparable (hd : VCAtMost H 1) {base g : X → Bool}
    (hb : base ∈ H) (hg : g ∈ H) {x y : X}
    (hx : g x ≠ base x) (hy : g y ≠ base y) :
    flips H base x ⊆ flips H base y ∨ flips H base y ⊆ flips H base x := by
  classical
  by_contra hn
  have h₁ : ¬ flips H base x ⊆ flips H base y := fun h => hn (Or.inl h)
  have h₂ : ¬ flips H base y ⊆ flips H base x := fun h => hn (Or.inr h)
  obtain ⟨f, hf, hfy⟩ := Set.not_subset.mp h₁
  obtain ⟨j, hj, hjx⟩ := Set.not_subset.mp h₂
  have hfH : f ∈ H := hf.1
  have hjH : j ∈ H := hj.1
  have hfY : f y = base y := by
    by_contra h
    exact hfy ⟨hfH, h⟩
  have hjX : j x = base x := by
    by_contra h
    exact hjx ⟨hjH, h⟩
  have hne : x ≠ y := by
    intro he
    subst y
    exact h₁ (fun _ h => h)
  have fitPair (b : X → Bool) (w : X → Bool)
      (wx : w x = b x) (wy : w y = b y) :
      ∀ z ∈ ({x,y} : Finset X), w z = b z := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact wx
    · exact wy
  have hs : Shatters H {x,y} := by
    intro b
    by_cases bx : b x = base x
    · by_cases by' : b y = base y
      · exact ⟨base, hb, fitPair b base bx.symm by'.symm⟩
      · exact ⟨j, hjH, fitPair b j (hjX.trans bx.symm) (bool_other _ _ _ hj.2 by')⟩
    · by_cases by' : b y = base y
      · exact ⟨f, hfH, fitPair b f (bool_other _ _ _ hf.2 bx) (hfY.trans by'.symm)⟩
      · exact ⟨g, hg, fitPair b g (bool_other _ _ _ hx bx) (bool_other _ _ _ hy by')⟩
  have h := hd {x,y} hs
  simp [hne] at h

lemma least_of_finite_chain {α : Type u} {β : Type v} (s : Finset α)
    (A : α → Set β) (hn : s.Nonempty)
    (hc : ∀ p ∈ s, ∀ q ∈ s, A p ⊆ A q ∨ A q ⊆ A p) :
    ∃ p ∈ s, ∀ q ∈ s, A p ⊆ A q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p,hp,hm⟩ := ih hs (fun q hq r hr => hc q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr))
      rcases hc a (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) with hap | hpa
      · refine ⟨a,Finset.mem_insert_self _ _, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact fun _ h => h
        · exact fun _ h => hm q hq (hap h)
      · refine ⟨p,Finset.mem_insert_of_mem hp, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hpa
        · exact hm q hq
    · refine ⟨a,Finset.mem_insert_self _ _, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact fun _ h => h
      · exact (hs ⟨q,hq⟩).elim

theorem compress_one (hd : VCAtMost H 1) : Compressible H 1 := by
  classical
  by_cases hex : ∃ base, base ∈ H
  · obtain ⟨base, hb⟩ := hex
    let A := flips H base
    let Key (S : Sample X) (p : X × Bool) : Prop :=
      p ∈ S ∧ p.2 ≠ base p.1 ∧ ∀ q ∈ S, q.2 ≠ base q.1 → A p.1 ⊆ A q.1
    let enc (S : Sample X) : Sample X :=
      if h : ∃ p, Key S p then {Classical.choose h} else ∅
    let dec (U : Sample X) (x : X) : Bool :=
      if ∃ p ∈ U, A p.1 ⊆ A x then !base x else base x
    refine ⟨enc, dec, ?_⟩
    rintro S ⟨g,hg,hfit⟩
    have getKey : (∃ q ∈ S, q.2 ≠ base q.1) → ∃ p, Key S p := by
      intro hq
      let P := S.filter fun p => p.2 ≠ base p.1
      have hn : P.Nonempty := by
        obtain ⟨q,hq,hbq⟩ := hq
        exact ⟨q,Finset.mem_filter.mpr ⟨hq,hbq⟩⟩
      have chain : ∀ p ∈ P, ∀ q ∈ P, A p.1 ⊆ A q.1 ∨ A q.1 ⊆ A p.1 := by
        intro p hp q hq
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        exact comparable hd hb hg
          ((hfit p.1 p.2 hp'.1) ▸ hp'.2)
          ((hfit q.1 q.2 hq'.1) ▸ hq'.2)
      obtain ⟨p,hp,hm⟩ := least_of_finite_chain P (fun p => A p.1) hn chain
      exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,
        fun q hq hdq => hm q (Finset.mem_filter.mpr ⟨hq,hdq⟩)⟩
    by_cases hk : ∃ p, Key S p
    · let p := Classical.choose hk
      have hp : Key S p := Classical.choose_spec hk
      have he : enc S = {p} := by simp only [enc,dite_eq_left hk,p]
      refine ⟨?_,?_,?_⟩
      · rw [he]
        exact Finset.singleton_subset_iff.mpr hp.1
      · rw [he,Finset.card_singleton]
      · intro x y hxy
        rw [he]
        by_cases hne : y ≠ base x
        · have hsub := hp.2.2 (x,y) hxy hne
          have htest : ∃ q ∈ ({p} : Sample X), A q.1 ⊆ A x :=
            ⟨p,Finset.mem_singleton_self p,hsub⟩
          simp only [dec,ite_eq_left htest]
          cases hbx : base x <;> cases y <;> simp_all
        · have htest : ¬ ∃ q ∈ ({p} : Sample X), A q.1 ⊆ A x := by
            rintro ⟨q,hq,hsub⟩
            have hqp := Finset.mem_singleton.mp hq
            subst q
            have hpFlip : g ∈ A p.1 := ⟨hg, (hfit p.1 p.2 hp.1) ▸ hp.2.1⟩
            exact (hsub hpFlip).2 ((hfit x y hxy).trans (not_ne_iff.mp hne))
          simp only [dec,ite_eq_right htest,not_ne_iff.mp hne]
    · have he : enc S = ∅ := by simp only [enc,dite_eq_right hk]
      refine ⟨by rw [he]; exact Finset.empty_subset _, by simp [he], ?_⟩
      intro x y hxy
      have hh : ¬ y ≠ base x := fun h => hk (getKey ⟨(x,y),hxy,h⟩)
      change dec (enc S) x = y
      rw [he]
      simpa [dec] using (not_ne_iff.mp hh).symm
  · refine ⟨fun _ => ∅, fun _ _ => false, ?_⟩
    rintro S ⟨g,hg,_⟩
    exact (hex ⟨g,hg⟩).elim

#print axioms compress_one
end SampleCompression.VCOne
