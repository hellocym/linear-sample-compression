import SampleCompressionExchangeWindow

/-! A hard state for a finite list, with a uniform margin between
the error of every listed predictor and every surviving hypothesis. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X}
variable {k d L : ℕ} {F : Finset (Sample X)} {T : Sample X}

lemma wealth_third (g : X → Bool) (hL : 18*L ≤ T.card)
    (he : 3*(Finset.univ.filter fun p : ↥T => g p.val.1 ≠ p.val.2).card ≤ Fintype.card ↥T) :
    (2:ℚ)^L ≤ wealth g T := by
  let n := (Finset.univ.filter fun p : ↥T => g p.val.1 ≠ p.val.2).card
  have eq (p : ↥T) : bet g p.val * (if g p.val.1 ≠ p.val.2 then 3 else 1) = 3/2 := by
    unfold bet
    by_cases h : g p.val.1 = p.val.2 <;> norm_num [h]
  have hx := Finset.prod_congr (s₁ := Finset.univ) rfl (fun p _ => eq p)
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const,Finset.prod_const,
    Finset.card_univ,Fintype.card_coe,← Finset.prod_subtype T (fun _ => Iff.rfl) (bet g)] at hx
  change wealth g T * (3:ℚ)^n = (3/2:ℚ)^T.card at hx
  rw [Fintype.card_coe] at he
  change 3*n ≤ T.card at he
  apply (pow_le_pow_iff_left₀ (by positivity) (wealth_nonneg g T) (by decide : 3 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < ((3:ℚ)^n)^3 by positivity)
  rw [← mul_pow (wealth g T),hx]
  calc
    _ ≤ (9/8:ℚ)^T.card * 3^T.card := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · rw [← pow_mul,mul_comm L 3]
        rw [show 18*L = 6*(3*L) by ring] at hL
        apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 9/8) hL)
        rw [pow_mul (9/8:ℚ)]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      · rw [← pow_mul,mul_comm n 3]
        exact pow_le_pow_right₀ (by norm_num) he
    _ = _ := by
      rw [← mul_pow,← pow_mul (3/2:ℚ),mul_comm T.card 3,pow_mul]
      norm_num

noncomputable def errors (T : Sample X) (g : X → Bool) :=
  Finset.univ.filter fun p : ↥T => g p.val.1 ≠ p.val.2

theorem separate [Fintype X] (h : Core J k F) (hd : VCAtMost H d) (hp : 0 < d)
    (G : Finset (X → Bool)) (hg : G.card < 2^L) (hk : 0 < k) (hl : 18*L ≤ k) :
    ∃ T ∈ F, ∃ B ⊆ T, B.card ≤ 32*d ∧
      (∀ g ∈ G, T.card < 3*(errors T g).card) ∧
      (∀ g ∈ H, Fits g B → 4*(errors T g).card < T.card) := by
  obtain ⟨T,ht,hm⟩ := least h G
  have hc := (h.legal T ht).2
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  let _ : Nonempty ↥T := hn.to_subtype
  let v (p : ↥T) := p.val.1
  obtain ⟨u,hu⟩ := net (pullback_vcAtMost hd v) hp (fun p => p.val.2)
  let B := Finset.univ.image fun i => (u i).val
  refine ⟨T,ht,B,?_,Finset.card_image_le.trans_eq (by simp),?_,?_⟩
  · intro p hB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    exact (u i).property
  · intro g hG
    by_contra! he
    have e : (2:ℚ)^L ≤ wealth g T := wealth_third g (by omega)
      (by rw [Fintype.card_coe]; exact he)
    have le := e.trans ((Finset.single_le_sum (f := fun f => wealth f T)
      (fun f _ => wealth_nonneg f T) hG).trans hm)
    exact hg.not_ge (by exact_mod_cast le)
  intro g hi fit
  have hh (i) : (g ∘ v) (u i) = (u i).val.2 :=
    fit _ _ (Finset.mem_image_of_mem (fun j => (u j).val) (Finset.mem_univ i))
  rw [← Fintype.card_coe T]
  exact hu _ ⟨g,hi,rfl⟩ hh

#print axioms separate

end SampleCompression.SeedResearch.Exchange
