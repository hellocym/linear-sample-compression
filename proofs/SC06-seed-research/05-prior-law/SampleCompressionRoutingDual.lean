import SampleCompressionPathReuse
import SampleCompressionSeedCount

/-! Dual shatter growth of the shared routing layout. Only the sum of
the costs of nonconstant rows is charged, not the depth of the layout. -/
namespace SampleCompression.SeedResearch.PathReuse
open scoped Classical
variable {X Y I : Type}

def basepoint : {X : Type} → Layout X → X
  | _, .tip => ()
  | _, .node _ _ A _ => Sum.inl (basepoint A)

noncomputable def mass (T : Layout X) (f : X → Bool) : ℕ :=
  if Uniform f then 0 else cost T f

noncomputable def stop (T : Layout X) (f : X → Bool) (b : Bool) : Bool :=
  if Uniform f then f (basepoint T) else b

lemma split_mass (A : Layout X) (B : Layout Y) (u v : Bool) (f : X ⊕ Y → Bool) :
    mass A (f ∘ Sum.inl) + mass B (f ∘ Sum.inr) ≤ mass (.node u v A B) f := by
  unfold mass
  by_cases h : Uniform f
  · obtain ⟨c,hc⟩ := h
    have hl : Uniform (f ∘ Sum.inl) := ⟨c,fun _ => hc _⟩
    have hr : Uniform (f ∘ Sum.inr) := ⟨c,fun _ => hc _⟩
    simp [hl,hr]
  rw [ite_eq_right h,cost]
  by_cases he : Free u v (f ∘ Sum.inl) (f ∘ Sum.inr)
  · simp only [ite_eq_left he]
    rcases he with ⟨hl,_⟩ | hu | hv
    · rw [ite_eq_left hl]; split <;> omega
    · rw [ite_eq_left (show Uniform (f ∘ Sum.inl) from ⟨u,hu⟩)]; split <;> omega
    rw [ite_eq_left (show Uniform (f ∘ Sum.inr) from ⟨v,hv⟩)]; split <;> omega
  simp only [ite_eq_right he]
  split <;> split <;> omega

lemma pass_left (A : Layout X) (B : Layout Y) (u v : Bool) (f : X ⊕ Y → Bool)
    (he : mass A (f ∘ Sum.inl) = mass (.node u v A B) f) :
    (∀ b, stop (.node u v A B) f b = stop A (f ∘ Sum.inl) b) ∧
      ∀ y, f (Sum.inr y) = stop A (f ∘ Sum.inl) v := by
  by_cases h : Uniform f
  · have hl : Uniform (f ∘ Sum.inl) := ⟨h.choose,fun _ => h.choose_spec _⟩
    simp only [stop,ite_eq_left h,ite_eq_left hl,Function.comp_apply]
    exact ⟨fun _ => (h.choose_spec _).trans (h.choose_spec _).symm,
      fun _ => (h.choose_spec _).trans (h.choose_spec _).symm⟩
  have hn : ¬ Uniform (f ∘ Sum.inl) := by
    intro hl
    simp only [mass,ite_eq_left hl,ite_eq_right h] at he
    exact (positive _ _).ne he
  simp only [stop,ite_eq_right h,ite_eq_right hn]
  refine ⟨fun _ => trivial,?_⟩
  by_cases hf : Free u v (f ∘ Sum.inl) (f ∘ Sum.inr)
  · rcases hf with ⟨hl,_⟩ | hu | hv
    · exact (hn hl).elim
    · exact (hn ⟨u,hu⟩).elim
    exact hv
  simp only [mass,ite_eq_right h,ite_eq_right hn,cost,ite_eq_right hf] at he
  have := positive B (f ∘ Sum.inr)
  omega

lemma pass_right (A : Layout X) (B : Layout Y) (u v : Bool) (f : X ⊕ Y → Bool)
    (he : mass B (f ∘ Sum.inr) = mass (.node u v A B) f) :
    (∀ b, stop (.node u v A B) f b = stop B (f ∘ Sum.inr) b) ∧
      ∀ x, f (Sum.inl x) = stop B (f ∘ Sum.inr) u := by
  by_cases h : Uniform f
  · have hr : Uniform (f ∘ Sum.inr) := ⟨h.choose,fun _ => h.choose_spec _⟩
    simp only [stop,ite_eq_left h,ite_eq_left hr,Function.comp_apply]
    exact ⟨fun _ => (h.choose_spec _).trans (h.choose_spec _).symm,
      fun _ => (h.choose_spec _).trans (h.choose_spec _).symm⟩
  have hn : ¬ Uniform (f ∘ Sum.inr) := by
    intro hr
    simp only [mass,ite_eq_left hr,ite_eq_right h] at he
    exact (positive _ _).ne he
  simp only [stop,ite_eq_right h,ite_eq_right hn]
  refine ⟨fun _ => trivial,?_⟩
  by_cases hf : Free u v (f ∘ Sum.inl) (f ∘ Sum.inr)
  · rcases hf with ⟨_,hr⟩ | hu | hv
    · exact (hn hr).elim
    · exact hu
    exact (hn ⟨v,hv⟩).elim
  simp only [mass,ite_eq_right h,ite_eq_right hn,cost,ite_eq_right hf] at he
  have := positive A (f ∘ Sum.inl)
  omega

def cap (n : ℕ) := if n = 0 then 1 else 6*n - 2

lemma cap_split {a b n : ℕ} (ha : a < n) (hb : b < n) (hs : a+b ≤ n) :
    cap a + cap b + 2 ≤ cap n := by
  unfold cap
  split <;> split <;> split <;> omega

variable [Fintype I]

/-- Include the two vectors obtained by filling every nonconstant row
with a common bit. These also pay for all skipped siblings on a path. -/
theorem dual_patterns (T : Layout X) (f : I → X → Bool) :
    ∃ P : Finset (I → Bool), P.card ≤ cap (∑ i, mass T (f i)) ∧
      (∀ x, (fun i => f i x) ∈ P) ∧ (∀ b, (fun i => stop T (f i) b) ∈ P) := by
  induction T with
  | tip =>
    refine ⟨{fun i => f i ()},?_,?_,?_⟩
    · simp only [Finset.card_singleton,cap]
      split <;> omega
    · intro x; cases x; simp
    intro b
    apply Finset.mem_singleton.mpr
    funext i
    have h : Uniform (f i) := ⟨f i (),fun x => congrArg _ (Subsingleton.elim _ _)⟩
    simp [stop,h,basepoint]
  | @node X Y u v A B ha hb =>
    let T := Layout.node u v A B
    let l (i : I) := f i ∘ Sum.inl
    let r (i : I) := f i ∘ Sum.inr
    let w := ∑ i, mass T (f i)
    let a := ∑ i, mass A (l i)
    let b := ∑ i, mass B (r i)
    have le (i) : mass A (l i) + mass B (r i) ≤ mass T (f i) :=
      split_mass A B u v (f i)
    have hw : a+b ≤ w := by
      unfold a b w
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => le i
    obtain ⟨P,hp,hpx,hps⟩ := ha l
    obtain ⟨Q,hq,hqx,hqs⟩ := hb r
    by_cases ea : a = w
    · have he (i) : mass A (l i) = mass T (f i) :=
        (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun j => mass A (l j))
          (g := fun j => mass T (f j)) (fun j _ => (Nat.le_add_right _ _).trans (le j))).mp
            ea i (Finset.mem_univ _)
      have step (i) := pass_left A B u v (f i) (he i)
      refine ⟨P,hp.trans_eq (congrArg cap ea),?_,?_⟩
      · rintro (x|y)
        · exact hpx x
        simpa only [funext (fun i => (step i).2 y)] using hps v
      intro c
      rw [funext (fun i => (step i).1 c)]
      exact hps c
    by_cases eb : b = w
    · have he (i) : mass B (r i) = mass T (f i) :=
        (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun j => mass B (r j))
          (g := fun j => mass T (f j)) (fun j _ => (Nat.le_add_left _ _).trans (le j))).mp
            eb i (Finset.mem_univ _)
      have step (i) := pass_right A B u v (f i) (he i)
      refine ⟨Q,hq.trans_eq (congrArg cap eb),?_,?_⟩
      · rintro (x|y)
        · rw [funext (fun i => (step i).2 x)]
          exact hqs u
        exact hqx y
      intro c
      rw [funext (fun i => (step i).1 c)]
      exact hqs c
    let Z := Finset.univ.image (fun c i => stop T (f i) c)
    refine ⟨(P ∪ Q) ∪ Z,?_,?_,?_⟩
    · have hz : Z.card ≤ 2 := Finset.card_image_le.trans (by simp)
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hp hq)) hz).trans
          (cap_split (a := a) (b := b) (n := w) (by omega) (by omega) hw))
    · rintro (x|y)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hpx x))
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (hqx y))
    exact fun c => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩)

theorem dual_linear (T : Layout X) (f : I → X → Bool) {k : ℕ}
    (h : ∀ i, cost T (f i) ≤ k) :
    ∃ P : Finset (I → Bool), P.card ≤ 6*Fintype.card I*k+1 ∧ ∀ x, (fun i => f i x) ∈ P := by
  obtain ⟨P,hp,hh,_⟩ := dual_patterns T f
  have he : (∑ i, mass T (f i)) ≤ Fintype.card I*k := by
    calc
      _ ≤ ∑ _i : I, k := Finset.sum_le_sum (fun i _ => by
        unfold mass
        split
        · exact Nat.zero_le _
        exact h i)
      _ = _ := by simp
  refine ⟨P,hp.trans ?_,hh⟩
  rw [Nat.mul_assoc]
  unfold cap
  split <;> omega

#print axioms dual_linear

/-- Even allowing a preprocessing map and a common input-dependent
flip, a layout of cost k has at most linearly many column patterns. -/
def Routed {Z : Type} (f : I → Z → Bool) (k : ℕ) : Prop :=
  ∃ (X : Type) (T : Layout X) (e : Z → X) (b : Z → Bool) (g : I → X → Bool),
    (∀ i, cost T (g i) ≤ k) ∧ ∀ i z, f i z = xor (b z) (g i (e z))

theorem routed_linear {Z : Type} {f : I → Z → Bool} {k : ℕ} (h : Routed f k) :
    ∃ Q : Finset (I → Bool), Q.card ≤ 2*(6*Fintype.card I*k+1) ∧
      ∀ z, (fun i => f i z) ∈ Q := by
  obtain ⟨X,T,e,b,g,hg,hf⟩ := h
  obtain ⟨P,hp,hh⟩ := dual_linear T g hg
  let Q := (Finset.univ : Finset Bool).product P
  refine ⟨Q.image (fun p i => xor p.1 (p.2 i)),Finset.card_image_le.trans ?_,?_⟩
  · unfold Q
    rw [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ hp
  intro z
  exact Finset.mem_image.mpr ⟨(b z,fun i => g i (e z)),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,hh _⟩,funext fun i => (hf i z).symm⟩

variable {n k m : ℕ}

/-- Membership of one vertex in an ordered edge, loops allowed. -/
def star (i : Fin n) (e : Fin n × Fin n) : Bool := decide (i = e.1 ∨ i = e.2)

def stars (n : ℕ) : Set (Fin n × Fin n → Bool) := Set.range star

def twoChoices (e : Fin n × Fin n) (a : Fin 2) := if a = 0 then star e.1 else star e.2

theorem star_prefix (n : ℕ) :
    SeedCount.PrefixList (stars n) (fun _ => 0) twoChoices := by
  rintro _ ⟨i,rfl⟩ z hz
  rcases of_decide_eq_true hz with rfl | rfl
  · exact ⟨0,fun x => by simp [twoChoices]⟩
  exact ⟨1,fun x => by simp [twoChoices]⟩

theorem star_vc (n : ℕ) : VCAtMost (stars n) 2 :=
  SeedCount.prefix_vc (star_prefix n) (by decide)

theorem star_compress (n : ℕ) : Compressible (stars n) 2 :=
  SeedCount.prefix_compress (d := 1) (star_prefix n) (by decide) (by decide)

theorem one_layout_limit (v : I ↪ Fin n) (h : Routed (fun i => star (v i)) k) :
    Fintype.card I ≤ 24*k+2 := by
  obtain ⟨Q,hq,hmem⟩ := routed_linear h
  let q (e : I × I) := fun i => star (v i) (v e.1,v e.2)
  let U := (Finset.univ : Finset (I × I))
  have eq {a b c d : I} (he : q (a,b) = q (c,d)) :
      (a,b) = (c,d) ∨ (a,b) = (d,c) := by
    have h1 := congrFun he a
    have h2 := congrFun he b
    have h3 := congrFun he c
    have h4 := congrFun he d
    simp [q,star,v.injective.eq_iff] at h1 h2 h3 h4
    simp only [Prod.mk.injEq]
    grind
  have hh : U.card ≤ 2 * (U.image q).card := by
    apply Finset.card_le_mul_card_image
    intro p hp
    obtain ⟨⟨c,d⟩,_,rfl⟩ := Finset.mem_image.mp hp
    have hs : U.filter (fun e => q e = q (c,d)) ⊆ {(c,d),(d,c)} := by
      rintro ⟨a,b⟩ ha
      exact Finset.mem_insert.mpr ((eq (Finset.mem_filter.mp ha).2).imp_right
        (fun he => Finset.mem_singleton.mpr he))
    exact (Finset.card_le_card hs).trans Finset.card_le_two
  have sub : U.image q ⊆ Q := by
    intro p hp
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
    exact hmem (v e.1,v e.2)
  have bound := hh.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans hq))
  unfold U at bound
  rw [Finset.card_univ,Fintype.card_prod] at bound
  by_contra! hn
  nlinarith

/-- A bounded union of bounded-cost layouts cannot contain even all VC2
classes. Each part is allowed its own layout, sign and input map. -/
theorem many_layouts (assign : Fin n → Fin m)
    (h : ∀ j, Routed (fun i : ↥(Finset.univ.filter (fun i => assign i = j)) => star i.val) k) :
    n ≤ (24*k+2)*m := by
  have hc : (Finset.univ : Finset (Fin n)).card ≤
      (24*k+2)*(Finset.univ : Finset (Fin m)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := assign) (fun i _ => Finset.mem_univ _)
    intro j _
    let U := Finset.univ.filter (fun i => assign i = j)
    let e : ↥U ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
    have hh := one_layout_limit e (h j)
    rw [Fintype.card_coe] at hh
    exact hh
  simpa using hc

#print axioms star_compress
#print axioms star_vc
#print axioms many_layouts

end SampleCompression.SeedResearch.PathReuse
