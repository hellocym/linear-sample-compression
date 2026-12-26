import SampleCompressionExchangeNet

/-! A short subset of a state that rules out all but an
exponentially small fraction of the current version space. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {G : Finset (X → Bool)} {H : Set (X → Bool)}
variable {k d L : ℕ} {F : Finset (Sample X)} {T : Sample X}

noncomputable def bet (g : X → Bool) (p : X × Bool) : ℚ :=
  if g p.1 = p.2 then 3/2 else 1/2

noncomputable def wealth (g : X → Bool) (T : Sample X) := ∏ p ∈ T, bet g p

lemma wealth_nonneg (g : X → Bool) (T : Sample X) : 0 ≤ wealth g T := by
  apply Finset.prod_nonneg
  intro p _
  unfold bet
  split <;> norm_num

lemma wealth_large (g : X → Bool) (hL : 6*L ≤ T.card)
    (he : 4*(Finset.univ.filter fun p : ↥T => g p.val.1 ≠ p.val.2).card ≤ Fintype.card ↥T) :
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
  change 4*n ≤ T.card at he
  apply (pow_le_pow_iff_left₀ (by positivity) (wealth_nonneg g T) (by decide : 4 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < ((3:ℚ)^n)^4 by positivity)
  rw [← mul_pow (wealth g T),hx]
  calc
    _ ≤ ((9/8:ℚ)^T.card)^4 * ((3:ℚ)^n)^4 := by
      have hl : (2:ℚ)^L ≤ (9/8:ℚ)^T.card := by
        apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 9/8) hL)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 4) (by positivity)
    _ ≤ ((9/8:ℚ)^4)^T.card * 3^T.card := by
      rw [← pow_mul,← pow_mul,← pow_mul,mul_comm T.card 4,mul_comm n 4]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,← pow_mul (3/2:ℚ),mul_comm T.card 4,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma least [Fintype X] (h : Core H k F) (G : Finset (X → Bool)) :
    ∃ T ∈ F, ∑ g ∈ G, wealth g T ≤ (G.card:ℚ) := by
  obtain ⟨w,hw,hn,hb⟩ := h.law
  have one (g : X → Bool) : ∑ t : ↥F, w t * wealth g t.val = 1 := by
    have good (x) : bet g (x,false) + bet g (x,true) = 2 := by
      cases he : g x <;> norm_num [bet,he]
    simpa only [test,Finset.mem_univ,ite_true,wealth] using hb (bet g) good Finset.univ
  obtain ⟨T,ht,hm⟩ := Finset.exists_min_image F (fun U => ∑ g ∈ G, wealth g U) h.nonempty
  refine ⟨T,ht,?_⟩
  calc
    _ = ∑ t : ↥F, w t * ∑ g ∈ G, wealth g T := by rw [← Finset.sum_mul,hn,one_mul]
    _ ≤ ∑ t : ↥F, w t * ∑ g ∈ G, wealth g t.val :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hm _ t.property) (hw t))
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [one,Finset.sum_const,nsmul_eq_mul,mul_one]

noncomputable def stay (G : Finset (X → Bool)) (B : Sample X) :=
  G.filter (fun g => Fits g B)

theorem shrink [Fintype X] (h : Core (↑G : Set (X → Bool)) k F) (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hp : 0 < d) (hk : 0 < k) (hL : 6*L ≤ k) :
    ∃ T ∈ F, ∃ B ⊆ T, B.card ≤ 32*d ∧ 2^L*(stay G B).card ≤ G.card := by
  obtain ⟨T,ht,hm⟩ := least h G
  have hc := (h.legal T ht).2
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  let _ : Nonempty ↥T := hn.to_subtype
  let v (p : ↥T) := p.val.1
  obtain ⟨u,hu⟩ := net (pullback_vcAtMost hd v) hp (fun p => p.val.2)
  let B := Finset.univ.image fun i => (u i).val
  have lim (g) (hg : g ∈ stay G B) : (2:ℚ)^L ≤ wealth g T := by
    obtain ⟨hg,fit⟩ := Finset.mem_filter.mp hg
    apply wealth_large _ (by omega)
    have hh (i) : (g ∘ v) (u i) = (u i).val.2 :=
      fit _ _ (Finset.mem_image_of_mem (fun j => (u j).val) (Finset.mem_univ i))
    exact (hu _ ⟨g,hg,rfl⟩ hh).le
  refine ⟨T,ht,B,?_,Finset.card_image_le.trans_eq (by simp),?_⟩
  · intro p hB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    exact (u i).property
  have le : (2:ℚ)^L*((stay G B).card:ℚ) ≤ (G.card:ℚ) := by
    calc
      _ = ∑ _g ∈ stay G B, (2:ℚ)^L := by simp [mul_comm]
      _ ≤ ∑ g ∈ stay G B, wealth g T := Finset.sum_le_sum lim
      _ ≤ ∑ g ∈ G, wealth g T := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => wealth_nonneg _ _)
      _ ≤ _ := hm
  exact_mod_cast le

variable {B : Sample X}

noncomputable def residual (F : Finset (Sample X)) (B : Sample X) :=
  (F.filter fun U => B ⊆ U).image fun U => U \ B

lemma mem_residual {V : Sample X} :
    V ∈ residual F B ↔ ∃ U ∈ F, B ⊆ U ∧ U \ B = V := by
  simp [residual,and_assoc]

/-- On every state, a single input admitting both replies is enough.
The input may depend on the state and the covering class. -/
def Replies (G : Set (X → Bool)) (F : Finset (Sample X)) (B : Sample X) :=
  ∀ U ∈ F, B ⊆ U → ∃ x, Move G (residual F B) (U \ B) x

lemma reply_core {H J : Set (X → Bool)} {T : Sample X} (h : Core H k F)
    (ht : T ∈ F) (hb : B ⊆ T) (hr : Replies J F B) :
    Core J (k-B.card) (residual F B) := by
  have mv (V) (hv : V ∈ residual F B) : ∃ x, Move J (residual F B) V x := by
    obtain ⟨U,hu,he,rfl⟩ := mem_residual.mp hv
    exact hr U hu he
  refine ⟨⟨_,mem_residual.mpr ⟨T,ht,hb,rfl⟩⟩,?_,mv⟩
  intro V hv
  obtain ⟨x,_,hx⟩ := mv V hv
  refine ⟨below (hx false).1 (Finset.subset_insert _ _),?_⟩
  obtain ⟨U,hu,he,rfl⟩ := mem_residual.mp hv
  rw [Finset.card_sdiff_of_subset he,(h.legal U hu).2]

lemma full_replies {G : Finset (X → Bool)} (h : Core (↑G : Set (X → Bool)) k F) :
    Replies (↑(stay G B) : Set (X → Bool)) F B := by
  intro U hu sub
  obtain ⟨x,hx,ms⟩ := h.move U hu
  refine ⟨x,fun b e => hx b (Finset.mem_sdiff.mp e).1,fun b => ?_⟩
  obtain ⟨⟨g,hg,fit⟩,next⟩ := ms b
  refine ⟨⟨g,Finset.mem_filter.mpr
    ⟨hg,fun _ _ e => fit _ _ (Finset.mem_insert_of_mem (sub e))⟩,?_⟩,?_⟩
  · exact fun _ _ e => fit _ _ (Finset.insert_subset_insert _ Finset.sdiff_subset e)
  intro p hp
  obtain ⟨hp,out⟩ := Finset.mem_sdiff.mp hp
  refine mem_residual.mpr ⟨_,next _ hp,?_,?_⟩
  · intro q hq
    have ne : q ≠ p := by rintro rfl; contradiction
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,sub hq⟩)
  ext q
  by_cases he : q = (x,b)
  · have n : (x,b) ∉ B := fun he => hx b (sub he)
    simp [he,swapIn,n]
  simp [swapIn,he,and_assoc]

lemma lock (h : Core (↑G : Set (X → Bool)) k F) (ht : T ∈ F) (hb : B ⊆ T) :
    ∃ A, Core (↑(stay G B) : Set (X → Bool)) (k-B.card) A := by
  exact ⟨_,reply_core h ht hb (full_replies h)⟩

#print axioms shrink
#print axioms lock

end SampleCompression.SeedResearch.Exchange
