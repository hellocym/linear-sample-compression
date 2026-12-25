import SampleCompressionMultisetTransfer

/-! Exact small weighted-tail tests, and the capacity of a shared prior. -/
namespace SampleCompression.SeedResearch
open scoped BigOperators
universe u v
variable {X : Type u} {G : Type v}

/-- At most two small coordinates force their total mass to be small;
otherwise there are three individually small coordinates. -/
theorem nine_weight_alternative (S : Finset X) (hS : S.card=9) (w : X→ℝ)
    (hw : ∀ x∈S, 0≤w x) (hw1 : ∑ x∈S,w x=1) :
    (∃ T : Finset X,T⊆S ∧ T.card=2 ∧ (∑ x∈T,w x)≤1/8) ∨
    (∃ T : Finset X,T⊆S ∧ T.card=3 ∧ ∀ x∈T,w x≤1/8) := by
  classical
  let L := S.filter (fun x => w x≤1/8)
  let H := S.filter (fun x => ¬w x≤1/8)
  have hcard : L.card+H.card=9 := by
    simpa only [L,H,hS] using Finset.card_filter_add_card_filter_not (s := S) (fun x => w x≤1/8)
  have hsum : (∑ x∈L,w x)+(∑ x∈H,w x)=1 := by
    simpa only [L,H,hw1] using Finset.sum_filter_add_sum_filter_not S (fun x => w x≤1/8) w
  by_cases hL : 3≤L.card
  · right
    obtain ⟨T,hTL,hTc⟩ := Finset.exists_subset_card_eq hL
    exact ⟨T,hTL.trans (Finset.filter_subset _ _),hTc,
      fun x hx => (Finset.mem_filter.mp (hTL hx)).2⟩
  · left
    have hH : 7≤H.card := by omega
    have hHn : H.Nonempty := Finset.card_pos.mp (by omega)
    have hlarge : (H.card:ℝ)*(1/8)<∑ x∈H,w x := by
      calc
        _ = ∑ _x∈H,(1/8:ℝ) := by simp
        _ < _ := Finset.sum_lt_sum_of_nonempty hHn fun x hx =>
          lt_of_not_ge (Finset.mem_filter.mp hx).2
    have hlow0 : 0≤∑ x∈L,w x := Finset.sum_nonneg fun x hx => hw x (Finset.mem_filter.mp hx).1
    have hL2 : L.card=2 := by
      by_contra hn
      have hH8 : 8≤H.card := by omega
      have hH8' : (8:ℝ)≤H.card := by exact_mod_cast hH8
      linarith
    have hH7 : (7:ℝ)≤H.card := by exact_mod_cast hH
    exact ⟨L,Finset.filter_subset _ _,hL2,by linarith⟩

/-- Eight coordinates have a point of weight at most one eighth. -/
theorem eight_weight_point (S : Finset X) (hS : S.card=8) (w : X→ℝ)
    (hw1 : ∑ x∈S,w x=1) : ∃ x∈S,w x≤1/8 := by
  classical
  by_contra! hn
  have hSn : S.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : (∑ _x∈S,(1/8:ℝ))<∑ x∈S,w x :=
    Finset.sum_lt_sum_of_nonempty hSn hn
  rw [hw1] at hlt
  norm_num [hS] at hlt

noncomputable def sharedTestMass (C : Finset G) (p : G→ℝ) (P : G→Prop) : ℝ :=
  by classical exact ∑ g∈C.filter P,p g

lemma sharedTestMass_mono {C : Finset G} {p : G→ℝ} {P Q : G→Prop}
    (hp : ∀ g∈C,0≤p g) (hPQ : ∀ g∈C,P g→Q g) :
    sharedTestMass C p P≤sharedTestMass C p Q := by
  classical
  unfold sharedTestMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro g hg
    obtain ⟨hgC,hgP⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hgC,hPQ g hgC hgP⟩
  · intro g hg _
    exact hp g (Finset.mem_filter.mp hg).1

/-- Pair-subset and triple-singleton event tests suffice for every
real weighting of a nine-coordinate sample. -/
theorem nine_exact_test_sufficient (S : Finset X) (hS : S.card=9)
    (C : Finset G) (p : G→ℝ) (E : G→Finset X) (B : ℕ)
    (hp : ∀ g∈C,0≤p g)
    (hpair : ∀ T : Finset X,T⊆S→T.card=2 →
      1≤(2:ℝ)^B*sharedTestMass C p (fun g => E g⊆T))
    (htriple : ∀ T : Finset X,T⊆S→T.card=3 →
      1≤(2:ℝ)^B*sharedTestMass C p (fun g => E g⊆T ∧ (E g).card≤1))
    (w : X→ℝ) (hw : ∀ x∈S,0≤w x) (hw1 : ∑ x∈S,w x=1) :
    1≤(2:ℝ)^B*sharedTestMass C p (fun g => (∑ x∈E g,w x)≤1/8) := by
  classical
  rcases nine_weight_alternative S hS w hw hw1 with ⟨T,hTS,hTc,hTw⟩ | ⟨T,hTS,hTc,hTw⟩
  · refine (hpair T hTS hTc).trans (mul_le_mul_of_nonneg_left
      (sharedTestMass_mono hp ?_) (by positivity))
    intro g _ hg
    exact (Finset.sum_le_sum_of_subset_of_nonneg hg
      (fun x hx _ => hw x (hTS hx))).trans hTw
  · refine (htriple T hTS hTc).trans (mul_le_mul_of_nonneg_left
      (sharedTestMass_mono hp ?_) (by positivity))
    intro g _ hg
    calc
      _ ≤ ∑ _x∈E g,(1/8:ℝ) := Finset.sum_le_sum fun x hx => hTw x (hg.1 hx)
      _ = ((E g).card:ℝ)*(1/8) := by simp
      _ ≤ 1/8 := by
        have h : ((E g).card:ℝ)≤1 := by exact_mod_cast hg.2
        linarith

/-- Each pair-test event is exactly achieved as the good event of
a rational weight with zero on the pair and 1/7 elsewhere. -/
theorem nine_pair_test_necessary (S : Finset X) (hS : S.card=9)
    (C : Finset G) (p : G→ℝ) (E : G→Finset X) (B : ℕ)
    (hp : ∀ g∈C,0≤p g)
    (hall : ∀ w : X→ℝ,(∀ x∈S,0≤w x)→(∑ x∈S,w x)=1 →
      1≤(2:ℝ)^B*sharedTestMass C p (fun g => (∑ x∈E g,w x)≤1/8))
    (T : Finset X) (hTS : T⊆S) (hTc : T.card=2) :
    1≤(2:ℝ)^B*sharedTestMass C p (fun g => E g⊆T) := by
  classical
  let w : X→ℝ := fun x => if x∉T then 1/7 else 0
  have hw : ∀ x,0≤w x := by intro x; unfold w; split <;> norm_num
  have hcomp : (S\T).card=7 := by rw [Finset.card_sdiff_of_subset hTS,hS,hTc]
  have heq : S.filter (fun x => x∉T)=S\T := by ext x; simp
  have hw1 : ∑ x∈S,w x=1 := by
    unfold w
    rw [← Finset.sum_filter,heq]
    norm_num [hcomp]
  refine (hall w (fun x _ => hw x) hw1).trans
    (mul_le_mul_of_nonneg_left (sharedTestMass_mono hp ?_) (by positivity))
  intro g _ he x hx
  by_contra hn
  have hxw : w x=1/7 := by simp [w,hn]
  have hle : w x≤∑ y∈E g,w y := Finset.single_le_sum (fun y _ => hw y) hx
  rw [hxw] at hle
  linarith

/-- Triple test is attained by rational weights 3/39 on the triple,
5/39 elsewhere. -/
theorem nine_triple_test_necessary (S : Finset X) (hS : S.card=9)
    (C : Finset G) (p : G→ℝ) (E : G→Finset X) (B : ℕ)
    (hp : ∀ g∈C,0≤p g)
    (hall : ∀ w : X→ℝ,(∀ x∈S,0≤w x)→(∑ x∈S,w x)=1 →
      1≤(2:ℝ)^B*sharedTestMass C p (fun g => (∑ x∈E g,w x)≤1/8))
    (T : Finset X) (hTS : T⊆S) (hTc : T.card=3) :
    1≤(2:ℝ)^B*sharedTestMass C p (fun g => E g⊆T ∧ (E g).card≤1) := by
  classical
  let w : X→ℝ := fun x => if x∈T then 3/39 else 5/39
  have hw : ∀ x,0≤w x := by intro x; unfold w; split <;> norm_num
  have hcomp : (S\T).card=6 := by rw [Finset.card_sdiff_of_subset hTS,hS,hTc]
  have hL : S.filter (fun x => x∈T)=T := by
    ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2,fun h => ⟨hTS h,h⟩⟩
  have hH : S.filter (fun x => x∉T)=S\T := by ext x; simp
  have hsumL : (∑ x∈T,w x)=3*(3/39:ℝ) := by
    calc
      _ = ∑ _x∈T,(3/39:ℝ) := Finset.sum_congr rfl fun x hx => by simp [w,hx]
      _ = _ := by simp [hTc]
  have hsumH : (∑ x∈S\T,w x)=6*(5/39:ℝ) := by
    calc
      _ = ∑ _x∈S\T,(5/39:ℝ) := Finset.sum_congr rfl fun x hx => by
        simp [w,(Finset.mem_sdiff.mp hx).2]
      _ = _ := by simp [hcomp]
  have hw1 : ∑ x∈S,w x=1 := by
    have he := Finset.sum_filter_add_sum_filter_not S (fun x=>x∈T) w
    rw [hL,hH,hsumL,hsumH] at he
    linarith
  refine (hall w (fun x _ => hw x) hw1).trans
    (mul_le_mul_of_nonneg_left (sharedTestMass_mono hp ?_) (by positivity))
  intro g _ he
  have hET : E g⊆T := by
    intro x hx
    by_contra hn
    have hxw : w x=5/39 := by simp [w,hn]
    have hle : w x≤∑ y∈E g,w y := Finset.single_le_sum (fun y _ => hw y) hx
    rw [hxw] at hle
    linarith
  refine ⟨hET,?_⟩
  have hsum : (∑ x∈E g,w x)=((E g).card:ℝ)*(3/39) := by
    calc
      _ = ∑ _x∈E g,(3/39:ℝ) := Finset.sum_congr rfl fun x hx => by simp [w,hET hx]
      _ = _ := by simp
  rw [hsum] at he
  by_contra! hc
  have hc' : (2:ℝ)≤(E g).card := by exact_mod_cast (show 2≤(E g).card by omega)
  linarith

/-- At eight sample points, testing each leave-one-out event suffices. -/
theorem eight_exact_test_sufficient (S : Finset X) (hS : S.card=8)
    (C : Finset G) (p : G→ℝ) (E : G→Finset X) (B : ℕ)
    (hp : ∀ g∈C,0≤p g)
    (htest : ∀ x∈S,1≤(2:ℝ)^B*sharedTestMass C p (fun g => E g⊆{x}))
    (w : X→ℝ) (hw : ∀ x∈S,0≤w x) (hw1 : ∑ x∈S,w x=1) :
    1≤(2:ℝ)^B*sharedTestMass C p (fun g => (∑ x∈E g,w x)≤1/8) := by
  classical
  obtain ⟨x,hx,hxw⟩ := eight_weight_point S hS w hw1
  refine (htest x hx).trans (mul_le_mul_of_nonneg_left
    (sharedTestMass_mono hp ?_) (by positivity))
  intro g _ hg
  have he : (∑ y∈E g,w y)≤∑ y∈{x},w y :=
    Finset.sum_le_sum_of_subset_of_nonneg hg (fun y hy _ => hw y (by have hy' : y=x := Finset.mem_singleton.mp hy; simpa [hy'] using hx))
  rw [Finset.sum_singleton] at he
  exact he.trans hxw

theorem eight_exact_test_necessary (S : Finset X) (hS : S.card=8)
    (C : Finset G) (p : G→ℝ) (E : G→Finset X) (B : ℕ)
    (hp : ∀ g∈C,0≤p g)
    (hall : ∀ w : X→ℝ,(∀ x∈S,0≤w x)→(∑ x∈S,w x)=1 →
      1≤(2:ℝ)^B*sharedTestMass C p (fun g => (∑ x∈E g,w x)≤1/8))
    (x : X) (hx : x∈S) :
    1≤(2:ℝ)^B*sharedTestMass C p (fun g => E g⊆{x}) := by
  classical
  let w : X→ℝ := fun y => if y∉({x}:Finset X) then 1/7 else 0
  have hw : ∀ y,0≤w y := by intro y; unfold w; split <;> norm_num
  have hTS : ({x}:Finset X)⊆S := Finset.singleton_subset_iff.mpr hx
  have hcomp : (S\{x}).card=7 := by rw [Finset.card_sdiff_of_subset hTS,hS,Finset.card_singleton]
  have heq : S.filter (fun y => y∉({x}:Finset X))=S\{x} := by ext y; simp
  have hw1 : ∑ y∈S,w y=1 := by
    unfold w
    rw [← Finset.sum_filter,heq]
    norm_num [hcomp]
  refine (hall w (fun y _ => hw y) hw1).trans
    (mul_le_mul_of_nonneg_left (sharedTestMass_mono hp ?_) (by positivity))
  intro g _ he y hy
  by_contra hn
  have hn' : y≠x := by simpa using hn
  have hxw : w y=1/7 := by simp [w,hn']
  have hle : w y≤∑ z∈E g,w z := Finset.single_le_sum (fun z _ => hw z) hy
  rw [hxw] at hle
  linarith

#print axioms eight_exact_test_sufficient
#print axioms eight_exact_test_necessary

/-- Counting lower bound for shared priors. Each target must receive
mass at least 1/M under some allowed key; each key has total mass <=1. -/
theorem shared_prior_capacity {K T : Type*} [Fintype K] [Fintype T]
    (p : K→T→ℝ) (M : ℕ) (hp : ∀ k t,0≤p k t)
    (hn : ∀ k, (∑ t,p k t)≤1)
    (hc : ∀ t,∃ k,1≤(M:ℝ)*p k t) :
    Fintype.card T≤M*Fintype.card K := by
  classical
  have hrow (t : T) : (1:ℝ)≤(M:ℝ)*(∑ k,p k t) := by
    obtain ⟨k,hk⟩ := hc t
    exact hk.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hp j t) (Finset.mem_univ k)) (by positivity))
  have hsum : (Fintype.card T:ℝ)≤(M:ℝ)*(Fintype.card K:ℝ) := by
    calc
      _ = ∑ _t : T,(1:ℝ) := by simp
      _ ≤ ∑ t : T,(M:ℝ)*(∑ k,p k t) := Finset.sum_le_sum fun t _ => hrow t
      _ = (M:ℝ)*(∑ k : K,∑ t : T,p k t) := by rw [← Finset.mul_sum,Finset.sum_comm]
      _ ≤ (M:ℝ)*(∑ _k : K,(1:ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hn k) (by positivity)
      _ = _ := by simp
  exact_mod_cast hsum

/-- Weighted event capacity: a single row may serve several targets, but
its maximum overlap bounds the total number of served targets per key.
This covers the case where each target chooses its key before its weight. -/
theorem shared_prior_event_capacity {K T R : Type*}
    [Fintype K] [Fintype T] [Fintype R]
    (p : K→R→ℝ) (good : K→T→R→Prop) [∀ k t g, Decidable (good k t g)]
    (M : ℕ) (cap : K→ℕ)
    (hp : ∀ k g,0≤p k g) (hn : ∀ k,(∑ g,p k g)≤1)
    (hc : ∀ t,∃ k,1≤(M:ℝ)*(∑ g,if good k t g then p k g else 0))
    (hcap : ∀ k g, (Finset.univ.filter (fun t => good k t g)).card≤cap k) :
    Fintype.card T≤M*(∑ k,cap k) := by
  classical
  let a (k : K) (t : T) := ∑ g, if good k t g then p k g else 0
  have ha (k : K) (t : T) : 0≤a k t := by
    unfold a
    exact Finset.sum_nonneg fun g _ => by split <;> simp [hp k g]
  have hrow (t : T) : (1:ℝ)≤(M:ℝ)*(∑ k,a k t) := by
    obtain ⟨k,hk⟩ := hc t
    exact hk.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => ha j t) (Finset.mem_univ k)) (by positivity))
  have hcol (k : K) : (∑ t,a k t)≤(cap k:ℝ) := by
    unfold a
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ g : R,(cap k:ℝ)*p k g := by
        apply Finset.sum_le_sum
        intro g _
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap k g) (hp k g)
      _ = (cap k:ℝ)*(∑ g,p k g) := by rw [← Finset.mul_sum]
      _ ≤ (cap k:ℝ)*1 := mul_le_mul_of_nonneg_left (hn k) (by positivity)
      _ = _ := mul_one _
  have hsum : (Fintype.card T:ℝ)≤(M:ℝ)*(∑ k : K,(cap k:ℝ)) := by
    calc
      _ = ∑ _t : T,(1:ℝ) := by simp
      _ ≤ ∑ t : T,(M:ℝ)*(∑ k,a k t) := Finset.sum_le_sum fun t _ => hrow t
      _ = (M:ℝ)*(∑ k : K,∑ t : T,a k t) := by rw [← Finset.mul_sum,Finset.sum_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hcol k) (by positivity)
  exact_mod_cast hsum

#print axioms shared_prior_event_capacity

/-- General moment capacity: replace binary incidence by any nonnegative
score; a row's total score across targets limits capacity. -/
theorem shared_prior_moment_capacity {K T R : Type*}
    [Fintype K] [Fintype T] [Fintype R]
    (p : K→R→ℝ) (score : K→T→R→ℝ) (M : ℝ) (cap : K→ℝ)
    (hM : 0≤M) (hcap0 : ∀ k,0≤cap k)
    (hp : ∀ k g,0≤p k g) (hs : ∀ k t g,0≤score k t g)
    (hn : ∀ k,(∑ g,p k g)≤1)
    (hc : ∀ t,∃ k,1≤M*(∑ g,p k g*score k t g))
    (hcap : ∀ k g, (∑ t,score k t g)≤cap k) :
    (Fintype.card T:ℝ)≤M*(∑ k,cap k) := by
  classical
  let a (k : K) (t : T) := ∑ g,p k g*score k t g
  have ha (k : K) (t : T) : 0≤a k t :=
    Finset.sum_nonneg fun g _ => mul_nonneg (hp k g) (hs k t g)
  have hrow (t : T) : (1:ℝ)≤M*(∑ k,a k t) := by
    obtain ⟨k,hk⟩ := hc t
    exact hk.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => ha j t) (Finset.mem_univ k)) hM)
  have hcol (k : K) : (∑ t,a k t)≤cap k := by
    unfold a
    rw [Finset.sum_comm]
    calc
      _ = ∑ g : R,p k g*(∑ t,score k t g) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.mul_sum]
      _ ≤ ∑ g : R,p k g*cap k :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hcap k g) (hp k g)
      _ = (∑ g,p k g)*cap k := by rw [Finset.sum_mul]
      _ ≤ 1*cap k := mul_le_mul_of_nonneg_right (hn k) (hcap0 k)
      _ = _ := one_mul _
  calc
    _ = ∑ _t : T,(1:ℝ) := by simp
    _ ≤ ∑ t : T,M*(∑ k,a k t) := Finset.sum_le_sum fun t _ => hrow t
    _ = M*(∑ k : K,∑ t : T,a k t) := by rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hcol k) hM

#print axioms shared_prior_moment_capacity

/-- Capacity bound for d-sparse proper targets and retained positive keys. -/
theorem sparse_support_prior_capacity (n d r B : ℕ)
    (p : ↥((Finset.univ : Finset (Fin n)).powerset.filter (fun U => U.card≤r)) →
      ↥((Finset.univ : Finset (Fin n)).powersetCard d)→ℝ)
    (hp : ∀ k t,0≤p k t) (hn : ∀ k,(∑ t,p k t)≤1)
    (hc : ∀ t,∃ k,1≤(2:ℝ)^B*p k t) :
    Nat.choose n d≤2^B*((Finset.univ : Finset (Fin n)).powerset.filter (fun U => U.card≤r)).card := by
  have hh := shared_prior_capacity p (2^B) hp hn
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc)
  simpa only [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using hh

/-- Positive pairs with at most one retained positive point: key is either
empty or one coordinate. The candidate restriction to proper pair targets
makes this a necessary prior budget bound. -/
theorem positive_pair_prior_capacity (n B : ℕ)
    (p : Option (Fin n)→↥((Finset.univ : Finset (Fin n)).powersetCard 2)→ℝ)
    (hp : ∀ k t,0≤p k t) (hn : ∀ k,(∑ t,p k t)≤1)
    (hc : ∀ t,∃ k,1≤(2:ℝ)^B*p k t) :
    Nat.choose n 2≤2^B*(n+1) := by
  have hh := shared_prior_capacity p (2^B) hp hn
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc)
  simpa [Nat.succ_eq_add_one] using hh

#print axioms sparse_support_prior_capacity
#print axioms positive_pair_prior_capacity

#print axioms nine_weight_alternative
#print axioms eight_weight_point
#print axioms nine_exact_test_sufficient
#print axioms nine_pair_test_necessary
#print axioms nine_triple_test_necessary
#print axioms shared_prior_capacity

end SampleCompression.SeedResearch
