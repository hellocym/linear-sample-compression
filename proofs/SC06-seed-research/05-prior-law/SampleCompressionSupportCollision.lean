import SampleCompressionSupportOrder

/-! Collision estimate for independently permuted thresholds followed
by independently selected Boolean gates on the existing inputs. -/
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I A : Type} [Fintype X] [Fintype I] {E : X → Finset I} {q : ℕ}

lemma random_gate [Fintype A] [DecidableEq A] (a b : A) :
    avg (fun f : A → Bool => bit (f a = f b)) = (bit (a = b)+1)/2 := by
  by_cases h : a = b
  · subst b
    simp [avg_const]
  let flip (f : A → Bool) (x : A) := if x = b then !(f x) else f x
  have hf : Function.Involutive flip := by
    intro f
    funext x
    by_cases hx : x = b <;> simp [flip,hx]
  let e := hf.toPerm
  let t (f : A → Bool) := bit (f a = f b)
  have one (f : A → Bool) : t f + t (e f) = 1 := by
    change bit (f a = f b) + bit (flip f a = flip f b) = _
    simp only [flip,ite_eq_right h,ite_true]
    cases f a <;> cases f b <;> norm_num [bit]
  have eq := avg_congr one
  rw [avg_add,avg_const,avg_equiv] at eq
  change avg t = _
  rw [show bit (a=b) = 0 from ite_eq_right h]
  linarith

abbrev Table (X I : Type) := X → (I → Bool) → Bool

noncomputable def collision {Y : Type} [Fintype Y] (S : Finset X) (h : Y → X → Bool) :=
  avg fun v => avg fun w => bit (∀ x ∈ S, h v x = h w x)

noncomputable def view (E : X → Finset I) (p : I → Perm X q)
    (v : I → Fin q) (x : X) (i : I) :=
  if i ∈ E x then cut (p i) (v i) x else false

noncomputable def run (E : X → Finset I) (p : I → Perm X q) (f : Table X I)
    (v : I → Fin q) : X → Bool :=
  combine E f (fun i => cut (p i) (v i))

noncomputable def fiber (E : X → Finset I) (T : Finset X) (i : I) :=
  T.filter fun x => i ∈ E x

lemma by_coord (p : I → Perm X q) (v w : I → Fin q) (T : Finset X) :
    (∏ x ∈ T, bit (view E p v x = view E p w x)) =
    ∏ i, bit (Agree (fiber E T i) (p i) (v i) (w i)) := by
  rw [bit_prod,bit_prod]
  apply congrArg bit
  apply propext
  constructor
  · intro h i _ x hx
    obtain ⟨hx,hi⟩ := Finset.mem_filter.mp hx
    simpa only [view,ite_eq_left hi] using congrFun (h _ hx) i
  intro h x hx
  funext i
  by_cases hi : i ∈ E x
  · simp only [view,ite_eq_left hi]
    exact h i (Finset.mem_univ _) x (Finset.mem_filter.mpr ⟨hx,hi⟩)
  simp only [view,ite_eq_right hi]

lemma gate_average (E : X → Finset I) (p : I → Perm X q) (v w : I → Fin q) (S : Finset X) :
    avg (fun f : Table X I => bit (∀ x ∈ S, run E p f v x = run E p f w x)) =
    (1/2:ℚ)^S.card * ∑ T ∈ S.powerset, ∏ i, bit (Agree (fiber E T i) (p i) (v i) (w i)) := by
  let h (x : X) (f : (I → Bool) → Bool) := bit (f (view E p v x) = f (view E p w x))
  have he (f : Table X I) : bit (∀ x ∈ S, run E p f v x = run E p f w x) =
      ∏ x ∈ S, h x (f x) := (bit_prod _ _).symm
  simp_rw [he]
  rw [avg_pi_sub S h]
  have hh (x) : avg (h x) = (1/2:ℚ)*(bit (view E p v x = view E p w x)+1) := by
    unfold h
    rw [random_gate]
    ring
  simp_rw [hh]
  rw [Finset.prod_mul_distrib,Finset.prod_const,
    Finset.prod_add (fun x => bit (view E p v x = view E p w x)) (fun _ => (1:ℚ))]
  simp only [Finset.prod_const_one,mul_one,by_coord]

#print axioms gate_average

lemma reorder {B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (p : A → B → C → D → ℚ) :
    avg (fun a => avg fun b => avg fun c => avg fun e => p a b c e) =
    avg (fun c => avg fun e => avg fun a => avg fun b => p a b c e) := by
  have move {U V W : Type} [Fintype U] [Fintype V] [Fintype W] (h : U → V → W → ℚ) :
      avg (fun u => avg fun v => avg fun w => h u v w) =
      avg (fun w => avg fun u => avg fun v => h u v w) := by
    calc
      _ = avg (fun u => avg fun w => avg fun v => h u v w) :=
        avg_congr (fun u => avg_swap (h u))
      _ = _ := avg_swap _
  refine (move (fun a b c => avg (p a b c))).trans ?_
  exact avg_congr (fun c => move (fun a b e => p a b c e))

lemma formula (E : X → Finset I) (S : Finset X) (q : ℕ) :
    avg (fun p : I → Perm X q => avg fun f => collision S (run E p f)) =
      (1/2:ℚ)^S.card * ∑ T ∈ S.powerset, ∏ i, moment q (fiber E T i) := by
  unfold collision
  rw [reorder]
  simp_rw [gate_average,avg_mul,avg_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  let h (i : I) (a b : Fin q) (p : Perm X q) := bit (Agree (fiber E T i) p a b)
  have eq (v w : I → Fin q) :
      avg (fun p : I → Perm X q => ∏ i, bit (Agree (fiber E T i) (p i) (v i) (w i))) =
      ∏ i, avg (h i (v i) (w i)) := avg_pi (fun i => h i (v i) (w i))
  have eq' (v : I → Fin q) :
      avg (fun w : I → Fin q => ∏ i, avg (h i (v i) (w i))) =
      ∏ i, avg (fun b => avg (h i (v i) b)) := avg_pi (fun i b => avg (h i (v i) b))
  simp_rw [eq,eq']
  exact avg_pi (fun i a => avg (fun b => avg (h i a b)))

lemma small_product {S T : Finset X} (hs : Dense E S) (ht : T ⊆ S)
    (hq : 4*(S.card+2) ≤ q) :
    ∏ i, moment q (fiber E T i) ≤ (27/32:ℚ)^T.card := by
  let P := ∏ i, moment q (fiber E T i)
  have non : 0 ≤ P := Finset.prod_nonneg (fun _ _ => moment_pos _)
  have lim : P^4 * (∏ i, volume E T i) ≤ 1 := by
    have he : ∏ i, (moment q (fiber E T i)^4 * volume E T i) ≤ ∏ _i : I, (1:ℚ) := by
      apply prod_mono
      · exact fun i _ => mul_nonneg (by positivity) (by linarith [vol_one E T i])
      intro i _
      have hh : (fiber E T i).card ≤ S.card :=
        (Finset.card_filter_le _ _).trans (Finset.card_le_card ht)
      exact moment_le (fiber E T i) (by omega)
    rw [Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_const_one] at he
    exact he
  have hh : P^4 * (2:ℚ)^T.card ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hs _ ht) (by positivity)).trans lim
  have h1 : P^4 ≤ (1/2:ℚ)^T.card := by
    rw [div_pow,one_pow]
    exact (le_div_iff₀ (by positivity)).mpr hh
  by_contra! bad
  have h2 : ((27/32:ℚ)^T.card)^4 < P^4 := pow_lt_pow_left₀ bad (by positivity) (by decide)
  rw [← pow_mul,mul_comm T.card 4,pow_mul] at h2
  exact h2.not_ge (h1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))

theorem collision_witness {S : Finset X} (hs : Dense E S) (hq : 4*(S.card+2) ≤ q) :
    ∃ (p : I → Perm X q) (f : Table X I), collision S (run E p f) ≤ (59/64:ℚ)^S.card := by
  obtain ⟨p,hp⟩ := avg_exists (fun p : I → Perm X q => avg fun f => collision S (run E p f))
  obtain ⟨f,hf⟩ := avg_exists (fun f => collision S (run E p f))
  refine ⟨p,f,hf.trans (hp.trans ?_)⟩
  rw [formula]
  have he : ∑ T ∈ S.powerset, (27/32:ℚ)^T.card = (27/32+1:ℚ)^S.card := by
    simpa only [Finset.prod_const,one_pow,mul_one] using
      (Finset.prod_add (fun _ : X => (27/32:ℚ)) (fun _ => 1) S).symm
  calc
    _ ≤ (1/2:ℚ)^S.card * ∑ T ∈ S.powerset, (27/32:ℚ)^T.card :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        (fun _ ht => small_product hs (Finset.mem_powerset.mp ht) hq)) (by positivity)
    _ = _ := by rw [he,← mul_pow]; norm_num

#print axioms formula
#print axioms collision_witness

end SampleCompression.SeedResearch.Support
