import SampleCompressionExchangeMass

/-! A size-sensitive bound by priority compression. The entire
scheme uses an unordered labeled subset with no extra information. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {G : Finset (X → Bool)} {k d L r : ℕ} {F : Finset (Sample X)}

lemma core_two (h : Core (↑G : Set (X → Bool)) k F) : 1 < G.card := by
  obtain ⟨T,ht⟩ := h.nonempty
  obtain ⟨x,_,hx⟩ := h.move T ht
  obtain ⟨a,ha,ea⟩ := (hx false).1
  obtain ⟨b,hb,eb⟩ := (hx true).1
  refine Finset.one_lt_card.mpr ⟨a,ha,b,hb,?_⟩
  rintro rfl
  exact Bool.false_ne_true ((ea x false (Finset.mem_insert_self _ _)).symm.trans
    (eb x true (Finset.mem_insert_self _ _)))

theorem core_size [Fintype X] (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hp : 0 < d) (h : Core (↑G : Set (X → Bool)) k F)
    (hk : 32*d*r+6*L ≤ k) : 2^(r*L) < G.card := by
  induction r generalizing G F k with
  | zero => simpa using core_two h
  | succ r ih =>
    rw [Nat.mul_succ] at hk
    obtain ⟨_,ht,B,sub,hb,le⟩ := shrink h hd hp (by omega) (show 6*L ≤ k by omega)
    obtain ⟨A,ha⟩ := lock h ht sub
    have hv : VCAtMost (↑(stay G B) : Set (X → Bool)) d := by
      intro U hu
      apply hd
      intro b
      obtain ⟨g,hg,he⟩ := hu b
      exact ⟨g,(Finset.mem_filter.mp hg).1,he⟩
    have lt := ih hv ha (by omega)
    rw [Nat.succ_mul,add_comm,pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (by positivity)) le

theorem finite [Fintype X] (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hn : G.card ≤ 2^(r*L)) :
    Compressible (↑G : Set (X → Bool)) (32*d*r+6*L) := by
  by_cases hp : 0 < d
  · exact compress (fun _ h => (core_size hd hp h le_rfl).not_ge hn)
  have hz : d = 0 := by omega
  subst d
  exact SideInformation.compressible_mono (compress_zero hd) (Nat.zero_le _)

/-- Finite hypothesis family on any domain. -/
theorem size_bound (hd : VCAtMost (↑G : Set (X → Bool)) d) (hn : G.card ≤ 2^(r*L)) :
    Compressible (↑G : Set (X → Bool)) (32*d*r+6*L) := by
  apply Compactness.compressible_of_finite_restrictions
  intro A
  let M := G.image fun g => fun x : ↥A => g x.val
  have eq : Compactness.Restrict (↑G : Set (X → Bool)) A = ↑M := by
    ext u
    simp only [Compactness.Restrict,M,Set.mem_image,Finset.mem_coe,Finset.mem_image]
  have hv := Compactness.vcAtMost_restrict hd A
  rw [eq] at hv ⊢
  exact finite hv (Finset.card_image_le.trans hn)

theorem root_bound {t : ℕ} (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hn : G.card ≤ 2^(d*t^2)) :
    Compressible (↑G : Set (X → Bool)) (38*d*t) := by
  rw [show 38*d*t = 32*d*t+6*(d*t) by ring]
  rw [show d*t^2 = t*(d*t) by ring] at hn
  exact size_bound hd hn

#print axioms core_size
#print axioms size_bound
#print axioms root_bound

open Support

lemma elementary (m : ℕ) (hm : 0 < m) : ((m:ℚ)⁻¹+1)^m ≤ 4 := by
  have pos : (m:ℚ) ≠ 0 := by positivity
  have hs : ∑ _i : Fin m, (m:ℚ)⁻¹ = 1 := by simp [mul_inv_cancel₀ pos]
  have h := (growth (fun _ : Fin m => (m:ℚ)⁻¹) (by intro _; positivity) hs).2
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,add_comm] using h

lemma trace_bound [Fintype X] {a : ℕ} (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hn : Fintype.card X ≤ d*2^a) : G.card ≤ 2^((a+2)*d) := by
  let S := (Finset.univ : Finset X)
  have sub : G.card ≤ (patterns S (↑G : Set (X → Bool))).card := by
    apply Finset.card_le_card_of_injOn (label S)
    · exact fun _ hg => mem_patterns _ hg
    intro g _ u _ he
    exact funext fun x => label_eq.mp he x (Finset.mem_univ _)
  let m : ℕ := 2^a
  have hm : 0 < m := by unfold m; positivity
  have hp : 1 ≤ (m:ℚ) := by exact_mod_cast hm
  have hl : (G.card:ℚ) ≤ 2^((a+2)*d) := by
    apply (show (G.card:ℚ) ≤ ((patterns S (↑G : Set (X → Bool))).card:ℚ) from
      by exact_mod_cast sub).trans
    apply (growth_vc hd S hp).trans
    have he : S.card ≤ m*d := by
      rw [mul_comm m d]
      simpa only [S,Finset.card_univ] using hn
    have hu : ((m:ℚ)⁻¹+1)^S.card ≤ 4^d := by
      apply le_trans (pow_le_pow_right₀ (show (1:ℚ) ≤ (m:ℚ)⁻¹+1 by
        linarith [inv_nonneg.mpr (show (0:ℚ) ≤ m by positivity)]) he)
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (elementary m hm) _
    rw [pow_mul,pow_add,show (2:ℚ)^a = (m:ℚ) by simp [m],mul_pow]
    have eq : (2:ℚ)^2 = 4 := by norm_num
    rw [eq]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  exact_mod_cast hl

theorem domain_bound [Fintype X] {H : Set (X → Bool)} {a t : ℕ} (hd : VCAtMost H d)
    (hn : Fintype.card X ≤ d*2^a) (ht : a+2 ≤ t^2) : Compressible H (38*d*t) := by
  let G := H.toFinset
  have eq : (↑G : Set (X → Bool)) = H := Set.coe_toFinset _
  rw [← eq] at hd ⊢
  apply root_bound hd
  apply (trace_bound hd hn).trans
  rw [mul_comm d (t^2)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d ht)

#print axioms domain_bound

end SampleCompression.SeedResearch.Exchange
