import SampleCompressionExchangeTrace

/-! A finite double-sampling estimate. One fair swap per pair
exactly pays for doubling the score on a missed test label. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {Y : Type} {m d : ℕ} {H : Set (Y → Bool)}

abbrev Pair (Y : Type) (m : ℕ) := (Fin m → Y) × (Fin m → Y)

def point (z : Pair Y m) (i : Fin m) (s : Bool) := if s then z.2 i else z.1 i

def flip (a : Fin m → Bool) (z : Pair Y m) : Pair Y m :=
  (fun i => point z i (a i),fun i => point z i (!a i))

lemma inverse (a : Fin m → Bool) : Function.Involutive (flip (Y := Y) a) := by
  intro z
  apply Prod.ext <;> funext i <;> cases he : a i <;> simp [flip,point,he]

def reward (b c : Bool) : ℚ := if b then (if c then 1 else 2) else 0

lemma reward_nonneg (b c) : 0 ≤ reward b c := by
  cases b <;> cases c <;> norm_num [reward]

lemma reward_avg (p : Bool → Bool) : avg (fun a => reward (p a) (p (!a))) ≤ 1 := by
  simp only [avg,Fintype.sum_bool,Fintype.card_bool,Bool.not_true,Bool.not_false]
  cases p false <;> cases p true <;> norm_num [reward]

def pay (r : Fin m → Bool → Bool) (a : Fin m → Bool) :=
  ∏ i, reward (r i (a i)) (r i (!a i))

lemma pay_pos (r : Fin m → Bool → Bool) (a : Fin m → Bool) : 0 ≤ pay r a :=
  Finset.prod_nonneg (fun _ _ => reward_nonneg _ _)

lemma mean_pi {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (f : A → B → ℚ) :
    avg (fun v : A → B => ∏ i, f i (v i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_fun,Finset.prod_div_distrib,Fintype.prod_sum,Finset.prod_const,
    Finset.card_univ,Nat.cast_pow]

lemma pay_avg (r : Fin m → Bool → Bool) : avg (pay r) ≤ 1 := by
  rw [show avg (pay r) = ∏ i, avg (fun b => reward (r i b) (r i (!b))) from
    mean_pi (fun i b => reward (r i b) (r i (!b)))]
  apply le_trans _ (Finset.prod_const_one (s := Finset.univ (α := Fin m)) (M := ℚ)).le
  apply prod_mono (fun i _ => avg_nonneg (fun _ => reward_nonneg _ _))
  exact fun i _ => reward_avg _

def matchBits (b : Y → Bool) (z : Pair Y m) (U : Finset (Fin m × Bool)) (i : Fin m) (a : Bool) :=
  decide (decide ((i,a) ∈ U) = b (point z i a))

lemma swapped (hd : VCAtMost H d) (b : Y → Bool) (z : Pair Y m)
    (g : Pair Y m → Y → Bool) (hg : ∀ y, g y ∈ H) :
    avg (fun a => ∏ i, reward
      (decide (g (flip a z) ((flip a z).1 i) = b ((flip a z).1 i)))
      (decide (g (flip a z) ((flip a z).2 i) = b ((flip a z).2 i)))) ≤
      (16:ℚ)^d*(17/16:ℚ)^(m*2) := by
  let v (j : Fin m × Bool) := point z j.1 j.2
  let A := patterns Finset.univ (PullbackClass H v)
  let w (a) (U) := pay (matchBits b z U) a
  have he : (A.card:ℚ) ≤ (16:ℚ)^d*(17/16:ℚ)^(m*2) := by
    have h := growth_vc (pullback_vcAtMost hd v) Finset.univ (show (1:ℚ) ≤ 16 by norm_num)
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      show (16:ℚ)⁻¹+1 = 17/16 by norm_num] at h
    exact h
  refine le_trans (b := ∑ U ∈ A, avg (fun a => w a U)) ?_ ?_
  · rw [← avg_sum]
    apply avg_le
    intro a
    let u := g (flip a z)
    let U := label Finset.univ (u ∘ v)
    have hu : U ∈ A := mem_patterns _ ⟨_,hg _,rfl⟩
    apply le_trans _ (Finset.single_le_sum (f := w a) (fun _ _ => pay_pos _ _) hu)
    have eq (i j) : matchBits b z U i j =
        decide (g (flip a z) (point z i j) = b (point z i j)) := by
      simp [matchBits,U,label,u,v]
    unfold w pay
    simp_rw [eq]
    exact le_rfl
  apply le_trans _ he
  exact (Finset.sum_le_sum (s := A) (fun U _ => pay_avg (matchBits b z U))).trans_eq (by simp)

end SampleCompression.SeedResearch.Exchange
