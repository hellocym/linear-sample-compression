import SampleCompressionSupportMean

/-! If two different markers are inserted in a random ordering,
their threshold rows can agree only if they are adjacent in the
order restricted to the test points and the two markers. -/
namespace SampleCompression.SeedResearch.Support
open scoped Classical
variable {A : Type} {B : Finset A} {a b : A}

def Last (B : Finset A) (r : A → ℕ) (a : A) : Prop := ∀ c ∈ B, r c ≤ r a

def Next (B : Finset A) (r : A → ℕ) (a b : A) : Prop :=
  r a < r b ∧ ∀ c ∈ B, r a < r c → r b ≤ r c

lemma swap_all [DecidableEq A] (ha : a ∈ B) (hb : b ∈ B) (P : A → Prop) :
    (∀ c ∈ B, P (Equiv.swap a b c)) ↔ ∀ c ∈ B, P c := by
  have hm (c) (hc : c ∈ B) : Equiv.swap a b c ∈ B := by
    by_cases e : c = a
    · simpa [e] using hb
    by_cases e' : c = b
    · simpa [e'] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne e e']
  exact ⟨fun h c hc => by simpa using h _ (hm c hc),fun h c hc => h _ (hm c hc)⟩

variable [Fintype A]

noncomputable def order (p : Equiv.Perm A) (a : A) := ((Fintype.equivFin A) (p a)).val

lemma order_inj (p : Equiv.Perm A) : Function.Injective (order p) :=
  fun _ _ he => p.injective ((Fintype.equivFin A).injective (Fin.ext he))

variable [DecidableEq A]

lemma last_bound (ha : a ∈ B) :
    1 ≤ (B.card:ℚ) * avg (fun p => bit (Last B (order p) a)) := by
  have eq (b) (hb : b ∈ B) :
      avg (fun p => bit (Last B (order p) b)) = avg (fun p => bit (Last B (order p) a)) := by
    rw [← avg_equiv (Equiv.mulRight (Equiv.swap a b)) (fun p => bit (Last B (order p) a))]
    apply avg_congr
    intro p
    change _ = bit (∀ c ∈ B, order p (Equiv.swap a b c) ≤ order p (Equiv.swap a b a))
    rw [Equiv.swap_apply_left,swap_all ha hb (fun c => order p c ≤ order p b)]
    rfl
  have one (p) : 1 ≤ ∑ b ∈ B, bit (Last B (order p) b) := by
    obtain ⟨b,hb,hm⟩ := Finset.exists_max_image B (order p) ⟨a,ha⟩
    have he : bit (Last B (order p) b) = 1 := ite_eq_left hm
    exact he.symm.le.trans (Finset.single_le_sum (fun _ _ => bit_pos _) hb)
  have hh := avg_le one
  rw [avg_const,avg_sum] at hh
  rwa [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul] at hh

lemma next_bound (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) :
    avg (fun p => bit (Next B (order p) a b)) ≤ 1/B.card := by
  let L := avg (fun p => bit (Last B (order p) a))
  let P := avg (fun p => bit (Next B (order p) a b))
  have eq (c) (hc : c ∈ B.erase a) :
      avg (fun p => bit (Next B (order p) a c)) = P := by
    obtain ⟨hne',hm⟩ := Finset.mem_erase.mp hc
    unfold P
    rw [← avg_equiv (Equiv.mulRight (Equiv.swap b c)) (fun p => bit (Next B (order p) a b))]
    apply avg_congr
    intro p
    change _ = bit (order p (Equiv.swap b c a) < order p (Equiv.swap b c b) ∧
      ∀ j ∈ B, order p (Equiv.swap b c a) < order p (Equiv.swap b c j) →
        order p (Equiv.swap b c b) ≤ order p (Equiv.swap b c j))
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hne hne'.symm,
      swap_all hb hm (fun j => order p a < order p j → order p c ≤ order p j)]
    rfl
  have one (p) : bit (Last B (order p) a) +
      (∑ c ∈ B.erase a, bit (Next B (order p) a c)) ≤ 1 := by
    let U := (B.erase a).filter (Next B (order p) a)
    have hc : (∑ c ∈ B.erase a, bit (Next B (order p) a c)) = (U.card:ℚ) := by
      simp only [bit,Finset.sum_boole,U]
    rw [hc]
    by_cases he : Last B (order p) a
    · have hz : U = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro c h
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
        exact h2.1.not_ge (he c (Finset.mem_erase.mp h1).2)
      simp [hz,bit,he]
    have hu : U.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro c h1 e h2
      obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp h1
      obtain ⟨he,he'⟩ := Finset.mem_filter.mp h2
      exact order_inj p (le_antisymm (hc'.2 e (Finset.mem_erase.mp he).2 he'.1)
        (he'.2 c (Finset.mem_erase.mp hc).2 hc'.1))
    rw [show bit (Last B (order p) a) = 0 from ite_eq_right he,zero_add]
    exact_mod_cast hu
  have hh := avg_le one
  rw [avg_add,avg_const,avg_sum,Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul] at hh
  have hsize : 1 < B.card := Finset.one_lt_card.mpr ⟨a,ha,b,hb,hne⟩
  have nn : (1:ℚ) < B.card := by exact_mod_cast hsize
  rw [Finset.card_erase_of_mem ha,Nat.cast_sub hsize.le,Nat.cast_one] at hh
  change L + ((B.card:ℚ)-1)*P ≤ 1 at hh
  have hl : 1 ≤ (B.card:ℚ)*L := last_bound ha
  change P ≤ _
  apply (le_div_iff₀ (by linarith : (0:ℚ)<B.card)).mpr
  by_contra! bad
  nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : (0:ℚ) ≤ B.card),
    mul_pos (sub_pos.mpr nn) (sub_pos.mpr bad)]

#print axioms next_bound

variable {X : Type} [Fintype X] {q : ℕ}

abbrev Perm (X : Type) (q : ℕ) := Equiv.Perm (X ⊕ Fin q)

noncomputable def cut (p : Perm X q) (j : Fin q) (x : X) : Bool :=
  decide (order p (.inl x) < order p (.inr j))

lemma cut_vc (p : Perm X q) : VCAtMost (Set.range (cut p)) 1 := by
  intro U hu
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  have step (u v : X) (h : u ∈ U) (k : v ∈ U) (n : u ≠ v) :
      order p (.inl u) < order p (.inl v) := by
    obtain ⟨_,⟨j,rfl⟩,hf⟩ := hu (fun z => decide (z = u))
    have h1 := hf u h
    have h2 := hf v k
    simp [cut,n.symm] at h1 h2
    exact h1.trans_le h2
  exact (step x y hx hy ne).not_ge (step y x hy hx (Ne.symm ne)).le

def Agree (T : Finset X) (p : Perm X q) (a b : Fin q) : Prop :=
  ∀ x ∈ T, cut p a x = cut p b x

lemma agree_bound (T : Finset X) (a b : Fin q) (ne : a ≠ b) :
    avg (fun p => bit (Agree T p a b)) ≤ 2/((T.card:ℚ)+2) := by
  let A := (Sum.inr a : X ⊕ Fin q)
  let B := (Sum.inr b : X ⊕ Fin q)
  have nab : A ≠ B := fun e => ne (Sum.inr.inj e)
  let U := insert A (insert B (T.image (Sum.inl : X → X ⊕ Fin q)))
  have ha : A ∈ U := Finset.mem_insert_self _ _
  have hb : B ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc : U.card = T.card + 2 := by
    simp [U,A,B,ne,Finset.card_image_of_injective _ Sum.inl_injective]
  have step (p : Perm X q) : bit (Agree T p a b) ≤
      bit (Next U (order p) A B) + bit (Next U (order p) B A) := by
    by_cases h : Agree T p a b
    · apply le_trans _ bit_or
      have facts (x) (hx : x ∈ T) :
          order p (.inl x) < order p A ↔ order p (.inl x) < order p B := by
        simpa [cut,A,B] using h x hx
      have alt : Next U (order p) A B ∨ Next U (order p) B A := by
        rcases lt_or_gt_of_ne ((order_inj p).ne nab) with he|he
        · refine Or.inl ⟨he,?_⟩
          intro j hj hlt
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact (lt_irrefl _ hlt).elim
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact le_rfl
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
          exact le_of_not_gt (fun e => hlt.not_ge ((facts x hx).mpr e).le)
        refine Or.inr ⟨he,?_⟩
        intro j hj hlt
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact le_rfl
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact (lt_irrefl _ hlt).elim
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
        exact le_of_not_gt (fun e => hlt.not_ge ((facts x hx).mp e).le)
      simp [h,alt]
    rw [show bit (Agree T p a b) = 0 from ite_eq_right h]
    exact add_nonneg (bit_pos _) (bit_pos _)
  apply (avg_le step).trans
  rw [avg_add]
  apply (add_le_add (next_bound ha hb nab) (next_bound hb ha nab.symm)).trans
  rw [hc,Nat.cast_add,Nat.cast_ofNat,← add_div,one_add_one_eq_two]

noncomputable def moment (q : ℕ) (T : Finset X) :=
  avg fun a : Fin q => avg fun b : Fin q => avg fun p => bit (Agree T p a b)

lemma moment_pos (T : Finset X) : 0 ≤ moment q T :=
  avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => bit_pos _

lemma moment_le (T : Finset X) (hq : 4*(T.card+2) ≤ q) :
    (moment q T)^4 * (1+2*(T.card:ℚ)) ≤ 1 := by
  have pos : 0 < q := by omega
  let _ : NeZero q := ⟨pos.ne'⟩
  by_cases hT : T.card = 0
  · rw [hT]
    simp [moment,Finset.card_eq_zero.mp hT,Agree,avg_const]
  let n : ℚ := T.card
  let R := moment q T
  have hp : 0 < (q:ℚ) := by exact_mod_cast pos
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ T.card by omega)
  have he : 4*(n+2) ≤ (q:ℚ) := by unfold n; exact_mod_cast hq
  have bound : R ≤ 2/(n+2)+1/(q:ℚ) := by
    apply avg_bound
    intro a
    have step (b : Fin q) : avg (fun p => bit (Agree T p a b)) ≤
        2/(n+2) + (if a = b then 1 else 0 : ℚ) := by
      by_cases h : a = b
      · subst b
        simp only [ite_true]
        apply avg_bound
        intro p
        rw [show bit (Agree T p a a) = 1 from ite_eq_left (fun _ _ => rfl)]
        exact le_add_of_nonneg_left (by positivity)
      rw [ite_eq_right h,add_zero]
      exact agree_bound T _ _ h
    apply (avg_le step).trans
    rw [avg_add,avg_const]
    simp [avg]
  have hr : 0 ≤ R := moment_pos T
  have h1 : R * (n+2) ≤ 9/4 := by
    have hn' : 0 < n+2 := by linarith
    have hh := mul_le_mul_of_nonneg_right bound hn'.le
    rw [add_mul,div_mul_cancel₀ _ hn'.ne',div_mul_eq_mul_div,one_mul] at hh
    have hl : (n+2)/(q:ℚ) ≤ 1/4 := (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith)
    linarith
  change R^4 * (1+2*n) ≤ 1
  by_cases h : T.card = 1
  · have eq : n = 1 := by unfold n; exact_mod_cast h
    have le : R ≤ 3/4 := by rw [eq] at h1; linarith
    rw [eq]
    nlinarith [pow_le_pow_left₀ hr le 4]
  have hn' : 2 ≤ n := by unfold n; exact_mod_cast (show 2 ≤ T.card by omega)
  have le : R ≤ 9/16 := by nlinarith
  have aux := mul_le_mul h1 (pow_le_pow_left₀ hr le 3) (pow_nonneg hr 3) (by norm_num)
  nlinarith [pow_nonneg hr 4]

#print axioms cut_vc
#print axioms moment_le

end SampleCompression.SeedResearch.Support
