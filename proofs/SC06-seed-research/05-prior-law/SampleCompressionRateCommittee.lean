import SampleCompressionRateHistogram

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Resampling
open Support

/-! The reconstruction rule is fixed before seeing any sample.
Randomness is used only to pick a legal unordered subset. -/
variable {X : Type} {H : Set (X → Bool)} {d L k : ℕ} {ε : ℚ}

def Pointwise (H : Set (X → Bool)) (k : ℕ) (ε : ℚ) :=
  ∃ R : Sample X → X → Bool, ∀ S, Realizable H S →
    ∃ (n : ℕ), 0 < n ∧ ∃ E : Fin n → Sample X,
      (∀ i, E i ⊆ S ∧ (E i).card ≤ k) ∧
      ∀ x ∈ S, avg (fun i => bit (R (E i) x.1 ≠ x.2)) ≤ ε

lemma key_transfer {A : Type} [Fintype A] [Nonempty A] {S : Sample X}
    {R : Sample X → X → Bool} {f : A → X → Bool}
    (ok : ∀ a, ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧
      ∀ x ∈ S, f a x.1 = x.2 → R T x.1 = x.2)
    (hit : ∀ x ∈ S, avg (fun a => bit (f a x.1 ≠ x.2)) ≤ ε) :
    ∃ (n : ℕ), 0 < n ∧ ∃ E : Fin n → Sample X,
      (∀ i, E i ⊆ S ∧ (E i).card ≤ k) ∧
      ∀ x ∈ S, avg (fun i => bit (R (E i) x.1 ≠ x.2)) ≤ ε := by
  choose T sub card transfer using ok
  let e := (Fintype.equivFin A).symm
  refine ⟨_,Fintype.card_pos,T ∘ e,fun i => ⟨sub _,card _⟩,fun x hx => ?_⟩
  apply le_trans _ (hit x hx)
  rw [← mean_reindex e (fun a => bit (f a x.1 ≠ x.2))]
  refine avg_le fun i => ?_
  by_cases hi : f (e i) x.1 = x.2
  · simp [hi,transfer _ x hx hi]
  · simp [bit,hi]; split <;> norm_num

theorem pointwise_rate (hd : VCAtMost H d) (hp : 0 < d) (hl : 0 < L) :
    Pointwise H (960*d*L+3) ((7/8)^L) := by
  have neL : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hl
  have neM : Nonempty (Fin (64*d)) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨R,ok⟩ := erase_counts _ (ensemble_rule (L := L) (m := 64*d) H)
  refine ⟨R,fun S hs => ?_⟩
  by_cases ne : S.Nonempty
  · obtain ⟨p,sum,acc⟩ := reservoir hd hp hs ne
    have pp : 0 < S.card := Finset.card_pos.mpr ne
    have live : Nonempty (Positions p) := Fintype.card_pos_iff.mp (by rw [count,sum]; positivity)
    let z := fun j : Positions p => j.1.val
    let f := fun u : Slots L (64*d) → Positions p => ensemble H (z ∘ u)
    apply key_transfer (f := f)
    · intro u
      obtain ⟨a,_,fit⟩ := hs
      have step := ok S ⟨a,fit⟩ (z ∘ u) (fun i => (u i).1.property)
      rw [show Fintype.card (Slots L (64*d)) = L*(64*d) by simp [Slots],
        show 15*(L*(64*d))+3 = 960*d*L+3 by ring] at step
      exact step
    intro x hx
    exact error_bound (m := 64*d) (fun v => learn H v x.1) z x.2 (acc x hx) L
  refine ⟨1,by decide,fun _ => ∅,fun _ => ⟨Finset.empty_subset _,by simp⟩,?_⟩
  exact fun x hx => False.elim (ne ⟨x,hx⟩)

#print axioms key_transfer
#print axioms pointwise_rate

end Resampling

end
end SampleCompression.SeedResearch.Rate
