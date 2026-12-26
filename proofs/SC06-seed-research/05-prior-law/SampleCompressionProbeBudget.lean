import SampleCompressionProbePermutation

/-! The auxiliary alphabet for a retained set has one factor for
each incident coordinate. A telescoping bound controls the cost of
all these local choices by the VC dimension, even for overlapping edges. -/
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
variable {I X : Type} {q : ℕ} {g : (I → Fin q) → X → Bool} {E : X → Finset I}
variable {K : Finset X} {U B : Finset I}

noncomputable def degree (E : X → Finset I) (K : Finset X) (i : I) :=
  (K.filter fun x => i ∈ E x).card

noncomputable def size (E : X → Finset I) (U : Finset I) (x : X) :=
  (U.filter fun i => i ∈ E x).card

def price (n : ℕ) : ℚ := 2 - 2/(n+1 : ℚ)

noncomputable def potential (E : X → Finset I) (K : Finset X) (U : Finset I) :=
  ∑ x ∈ K, price (size E U x)

lemma price_drop {n b m : ℕ} (hb : b ≤ n) (hn : n ≤ m) (hm : 0 < m) :
    (b : ℚ) / (m:ℚ)^2 ≤ price n - price (n-b) := by
  have hb' : (b : ℚ) ≤ n := by exact_mod_cast hb
  have hn' : (n : ℚ) ≤ m := by exact_mod_cast hn
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  unfold price
  rw [Nat.cast_sub hb]
  have hp : 0 < (n : ℚ)-b+1 := by linarith
  have hmp : 0 < (m : ℚ) := by linarith
  by_cases bz : b = 0
  · simp [bz]
  have hb1 : (1 : ℚ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h : ((n : ℚ)+1)*(n-b+1) ≤ (2*m)*m :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) b)]

lemma price_mono {a b : ℕ} (h : a ≤ b) : price a ≤ price b := by
  unfold price
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

lemma split_size (E : X → Finset I) (h : B ⊆ U) (x : X) :
    size E (U \ B) x + size E B x = size E U x := by
  have hh := Finset.sum_sdiff (f := fun i => if i ∈ E x then (1:ℕ) else 0) h
  simpa only [Finset.sum_boole,Nat.cast_id,size] using hh

lemma pot_mono (E : X → Finset I) (K : Finset X) (h : B ⊆ U) :
    potential E K (U \ B) ≤ potential E K U := by
  apply Finset.sum_le_sum
  intro x _
  exact price_mono (by have := split_size E h x; omega)

lemma pot_bound (E : X → Finset I) (K : Finset X) (U : Finset I) :
    potential E K U ≤ 2*K.card := by
  have h : ∀ x ∈ K, price (size E U x) ≤ 2 := by
    intro x _
    unfold price
    exact sub_le_self _ (by positivity)
  simpa [potential,mul_comm] using Finset.sum_le_sum h

lemma sum_degree (E : X → Finset I) (K : Finset X) (B : Finset I) :
    ∑ i ∈ B, (degree E K i : ℚ) = ∑ x ∈ K, (size E B x : ℚ) := by
  have h := Finset.sum_comm (s := B) (t := K) (f := fun i x =>
    if i ∈ E x then (1:ℚ) else 0)
  simpa only [Finset.sum_boole,degree,size] using h

lemma pay (h : B ⊆ U) (hp : 0 < B.card) (hmax : ∀ x ∈ K, size E U x ≤ B.card) :
    ∑ i ∈ B, (degree E K i : ℚ)/(B.card:ℚ)^2 ≤
      potential E K U - potential E K (U \ B) := by
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,sum_degree,Finset.sum_mul,potential,potential,← Finset.sum_sub_distrib]
  simp only [← div_eq_mul_inv]
  apply Finset.sum_le_sum
  intro x hx
  have eq := split_size E h x
  have he : size E (U \ B) x = size E U x - size E B x := by omega
  rw [he]
  exact price_drop (by omega) (hmax x hx) hp

#print axioms pay

/-- Affine cost bound with no product of the local budget and the
degree term. This is essential when each local key has many points. -/
def Affordable (E : X → Finset I) (K : Finset X) (r : ℕ) (A : I → ℕ) : Prop :=
  ∀ i m, 0 < m → (Nat.clog 2 (A i) : ℚ) ≤
    (2*width m+1)*r+1+2*((degree E K i : ℚ)/(m:ℚ)^2)

def Capped (q r : ℕ) (A : I → ℕ) : Prop :=
  ∀ i, Nat.clog 2 (A i) ≤ (2*width q+1)*r+1

variable {r : ℕ}

lemma block_cost {A : I → ℕ} (h : B ⊆ U) (hp : 0 < B.card)
    (hmax : (∀ x ∈ K, size E U x ≤ B.card) ∨
      (B.card = q ∧ 2 ≤ q ∧ Capped q r A))
    (ha : Affordable E K r A) :
    ∑ i ∈ B, (Nat.clog 2 (A i) : ℚ) ≤
      ((2*width B.card+1)*r+1)*(B.card:ℚ) +
      2*(potential E K U - potential E K (U \ B)) := by
  have base : (∑ _i ∈ B, (((2:ℚ)*width B.card+1)*r+1)) =
      ((2*width B.card+1)*r+1)*(B.card:ℚ) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rcases hmax with hm|⟨eq,_,hcap⟩
  · have hh := Finset.sum_le_sum (s := B) (fun i _ => ha i _ hp)
    rw [Finset.sum_add_distrib,base,← Finset.mul_sum] at hh
    exact hh.trans (by gcongr; exact pay h hp hm)
  have ht : ∀ i ∈ B, (Nat.clog 2 (A i) : ℚ) ≤ (2*width B.card+1)*r+1 := by
    intro i _
    rw [eq]
    exact_mod_cast hcap i
  exact (Finset.sum_le_sum ht).trans (by rw [base]; linarith [pot_mono E K h])

/-- The cap is needed only when a single probe can read more than q slots. -/
theorem allocation (hr : Rich E g) (hq : 2 ≤ q) (A : I → ℕ)
    (ha : Affordable E K r A)
    (hc : ∀ x ∈ K, q < (E x).card → Capped q r A)
    (U : Finset I) (hu : ∀ i ∈ U, ∃ x ∈ K, i ∈ E x) :
    ∃ T, Forces g U T ∧
      ∑ i ∈ U, (Nat.clog 2 (A i) : ℚ) ≤ (7*r+1)*U.card+24*r*T.card+2*potential E K U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases emp : U.Nonempty
    · obtain ⟨i,hi⟩ := emp
      obtain ⟨x,hx,hix⟩ := hu i hi
      obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image K (size E U) ⟨x,hx⟩
      have pos : 0 < size E U z :=
        (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hix⟩⟩).trans_le (hmax x hx)
      obtain ⟨B,hB,eq⟩ := Finset.exists_subset_card_eq (s := U.filter fun i => i ∈ E z)
        (min_le_left (size E U z) q)
      have sub : B ⊆ U := fun _ hb => (Finset.mem_filter.mp (hB hb)).1
      have edge : B ⊆ E z := fun _ hb => (Finset.mem_filter.mp (hB hb)).2
      have hp : 0 < B.card := by omega
      have step : U \ B ⊂ U := by
        refine ⟨Finset.sdiff_subset,fun he => ?_⟩
        obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
        exact (Finset.mem_sdiff.mp (he (sub hj))).2 hj
      obtain ⟨T,ht,hcost⟩ := ih _ step (fun j hj => hu j (Finset.mem_sdiff.mp hj).1)
      obtain ⟨W,hw,hb⟩ := permutation_group hr hq B edge (by omega)
      obtain ⟨hf,hd⟩ := ht.join hw Finset.disjoint_sdiff.symm
      rw [Finset.sdiff_union_of_subset sub] at hf
      have localCost := block_cost (A := A) (q := q) (K := K) (E := E) sub hp (by
        by_cases he : size E U z ≤ q
        · exact Or.inl (fun y hy => (hmax y hy).trans (by omega))
        have e : size E U z ≤ (E z).card :=
          Finset.card_le_card (fun _ hy => (Finset.mem_filter.mp hy).2)
        exact Or.inr ⟨by omega,hq,hc z hz (by omega)⟩) ha
      have bound : (B.card:ℚ)*width B.card ≤ 3*B.card+12*W.card := by exact_mod_cast hb
      have card : ((U \ B).card:ℚ) + B.card = U.card := by
        exact_mod_cast (show (U \ B).card + B.card = U.card by
          rw [Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)])
      refine ⟨T ∪ W,hf,?_⟩
      rw [← Finset.sum_sdiff sub,hd,Nat.cast_add]
      have nn : (0:ℚ) ≤ r := by positivity
      linarith only [hcost,localCost,congrArg (fun z : ℚ => (7*r+1)*z) card,
        mul_le_mul_of_nonneg_left bound nn]
    rw [Finset.not_nonempty_iff_eq_empty.mp emp]
    exact ⟨∅,fun _ => ⟨fun _ => ⟨0,by omega⟩,by simp⟩,by simp [potential,price,size]⟩

theorem budget {H : Set (X → Bool)} {d : ℕ} (hd : VCAtMost H d)
    (hr : Rich E g) (hq : 2 ≤ q) (hg : ∀ v, g v ∈ H) (A : I → ℕ)
    (ha : Affordable E K r A)
    (hc : ∀ x ∈ K, q < (E x).card → Capped q r A)
    (U : Finset I) (hu : ∀ i ∈ U, ∃ x ∈ K, i ∈ E x) :
    ∑ i ∈ U, Nat.clog 2 (A i) ≤ (31*r+1)*d+4*K.card := by
  obtain ⟨T,ht,hcost⟩ := allocation hr hq A ha hc U hu
  obtain ⟨V,hv,hv'⟩ := all_coords hr hq U (fun i hi => by
    obtain ⟨x,_,hx⟩ := hu i hi
    exact ⟨x,hx⟩)
  have h1 : (T.card:ℚ) ≤ d := by exact_mod_cast ht.bound hg hd
  have h2 : (U.card:ℚ) ≤ d := by rw [← hv']; exact_mod_cast hv.bound hg hd
  have h3 : ∑ i ∈ U, (Nat.clog 2 (A i) : ℚ) ≤ (31*r+1)*d+4*K.card := by
    linarith [pot_bound E K U,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℚ) r),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℚ) r)]
  exact_mod_cast h3

#print axioms budget

end SampleCompression.SeedResearch.Probe
