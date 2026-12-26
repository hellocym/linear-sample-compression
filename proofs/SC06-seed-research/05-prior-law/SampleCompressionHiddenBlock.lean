import SampleCompressionThresholdProduct

/-! An obstruction to replacing total concepts by arbitrary hereditary
families of partial samples. A retained set misses an entire binary block.
On that block any fixed decoder must predict all the successive bits. -/
namespace SampleCompression.SeedResearch.HiddenBlock
open scoped Classical
variable {I X : Type} {s k B : ℕ}

def PartialVCOne (P : Sample X → Prop) : Prop :=
  ∀ x z : X, ¬ ∀ b c : Bool, ∃ S, P S ∧ (x,b) ∈ S ∧ (z,c) ∈ S

def Scheme (P : Sample X → Prop) (k B : ℕ) : Prop :=
  ∃ D : Sample X → Fin B → X → Bool, ∀ S, P S →
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ k ∧ ∃ b, Fits (D K b) S

def Budget (R : I → I → Prop) (k : ℕ) : Prop :=
  ∀ U : Finset I, ∃ E ⊆ U, E.card ≤ k ∧ ∀ i ∈ U, ∃ j ∈ E, j = i ∨ R j i

abbrev Row (I : Type) (s : ℕ) := I → Fin s → Bool
abbrev Point (I : Type) (s : ℕ) := (I × Fin s) × Row I s

variable (R : I → I → Prop)

def visible (p q : I × Fin s) : Prop :=
  if p.1 = q.1 then q.2 < p.2 else R p.1 q.1

noncomputable def input (y : Row I s) (p : I × Fin s) : Point I s :=
  (p,fun j b => if visible R p (j,b) then y j b else false)

noncomputable def exampleAt (y : Row I s) (p : I × Fin s) :=
  (input R y p,y p.1 p.2)

variable [Fintype I]

noncomputable def sample (y : Row I s) : Sample (Point I s) :=
  Finset.univ.image (exampleAt R y)

def partials (S : Sample (Point I s)) : Prop := ∃ y, S ⊆ sample R y

lemma mem_sample {y : Row I s} {x : Point I s} {b : Bool} :
    (x,b) ∈ sample R y ↔ input R y x.1 = x ∧ y x.1.1 x.1.2 = b := by
  constructor
  · intro h
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
    rw [← (Prod.mk.inj he).1,← (Prod.mk.inj he).2]
    exact ⟨rfl,rfl⟩
  rintro ⟨hx,hb⟩
  exact Finset.mem_image.mpr ⟨x.1,Finset.mem_univ _,Prod.ext hx hb⟩

lemma consistent {S : Sample (Point I s)} (h : partials R S) :
    ∃ f, Fits f S := by
  obtain ⟨y,hy⟩ := h
  exact ⟨fun x => y x.1.1 x.1.2,fun _ _ hx => ((mem_sample R).mp (hy hx)).2⟩

lemma forced {x z : Point I s} (h : visible R x.1 z.1)
    {b c : Bool} (hp : ∃ S, partials R S ∧ (x,b) ∈ S ∧ (z,c) ∈ S) :
    x.2 z.1.1 z.1.2 = c := by
  obtain ⟨_,⟨y,hy⟩,h1,h2⟩ := hp
  have hx := ((mem_sample R).mp (hy h1)).1
  have hz := ((mem_sample R).mp (hy h2)).2
  exact (congrArg (fun w : Point I s => w.2 z.1.1 z.1.2) hx).symm.trans
    ((ite_eq_left h).trans hz)

theorem low (hR : ∀ i j, i ≠ j → R i j ∨ R j i) :
    PartialVCOne (partials (s := s) R) := by
  intro x z hp
  by_cases he : x.1 = z.1
  · obtain ⟨_,⟨y,hy⟩,h1,h2⟩ := hp false true
    have hx := ((mem_sample R).mp (hy h1)).2
    have hz := ((mem_sample R).mp (hy h2)).2
    rw [he] at hx
    exact Bool.false_ne_true (hx.symm.trans hz)
  have vis : visible R x.1 z.1 ∨ visible R z.1 x.1 := by
    by_cases e : x.1.1 = z.1.1
    · have hn : x.1.2 ≠ z.1.2 := fun h => he (Prod.ext e h)
      simp only [visible,ite_eq_left e,ite_eq_left e.symm]
      exact (lt_or_gt_of_ne hn).symm
    simp only [visible,ite_eq_right e,ite_eq_right (Ne.symm e)]
    exact hR _ _ e
  rcases vis with h|h
  · exact Bool.false_ne_true ((forced R h (hp false false)).symm.trans
      (forced R h (hp false true)))
  have hp' (b c) : ∃ S, partials R S ∧ (z,b) ∈ S ∧ (x,c) ∈ S := by
    obtain ⟨S,hS,hx,hz⟩ := hp c b
    exact ⟨S,hS,hz,hx⟩
  exact Bool.false_ne_true ((forced R h (hp' false false)).symm.trans
    (forced R h (hp' false true)))

omit [Fintype I] in
lemma recover {y w : Row I s} (i : I) (he : ∀ j, j ≠ i → y j = w j)
    {f : Point I s → Bool} (hy : ∀ a, f (input R y (i,a)) = y i a)
    (hw : ∀ a, f (input R w (i,a)) = w i a) :
    y = w := by
  funext j
  by_cases e : j = i
  · subst j
    funext a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      have hx : input R y (i,a) = input R w (i,a) := by
        refine Prod.ext rfl ?_
        funext j b
        simp only [input,visible]
        by_cases hji : i = j
        · subst j
          simp only [ite_true]
          split
          · rename_i h
            rw [ih b h]
          rfl
        rw [he j (Ne.symm hji)]
      exact (hy a).symm.trans ((congrArg f hx).trans (hw a))
  exact he j e

#print axioms low
#print axioms recover

def pos (x : Point I s × Bool) := x.1.1

lemma as_image {K : Sample (Point I s)} {y : Row I s} (h : K ⊆ sample R y) :
    K = (K.image pos).image (exampleAt R y) := by
  have hh (p) (hp : p ∈ K) : exampleAt R y (pos p) = p := by
    obtain ⟨q,_,he⟩ := Finset.mem_image.mp (h hp)
    rw [← he]
    rfl
  ext p
  constructor
  · exact fun hp => Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hp,hh p hp⟩
  intro hp
  obtain ⟨_,hq,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q,hk,rfl⟩ := Finset.mem_image.mp hq
  rw [hh q hk]
  exact hk

lemma same_key {i : I} {y w : Row I s} (he : ∀ j, j ≠ i → y j = w j)
    {J : Finset (I × Fin s)} (h : ∀ p ∈ J, p.1 ≠ i ∧ ¬ R p.1 i) :
    J.image (exampleAt R y) = J.image (exampleAt R w) := by
  apply Finset.image_congr
  intro p hp
  obtain ⟨hne,hn⟩ := h p hp
  refine Prod.ext ?_ (congrFun (he _ hne) _)
  refine Prod.ext rfl ?_
  funext j a
  simp only [exampleAt,input,visible]
  by_cases e : j = i
  · subst j
    simp only [ite_eq_right hne,ite_eq_right hn]
  rw [he j e]

/-- One symbol from an alphabet of size B is allowed in addition to k
labeled examples. Only the positions of the retained examples count. -/
theorem tradeoff (hm : ¬ Budget R k) (h : Scheme (partials (s := s) R) k B) :
    2^s ≤ (Fintype.card I*s + 1)^k * B := by
  obtain ⟨D,hd⟩ := h
  unfold Budget at hm
  push Not at hm
  obtain ⟨U,hu⟩ := hm
  let T (y : Row I s) := (sample R y).filter fun z => (pos z).1 ∈ U
  choose K hk size b fit using fun y : Row I s =>
    hd (T y) ⟨y,Finset.filter_subset _ _⟩
  have sub (y) : K y ⊆ sample R y := (hk y).trans (Finset.filter_subset _ _)
  have eval (y) (i) (hi : i ∈ U) (a : Fin s) :
      D (K y) (b y) (input R y (i,a)) = y i a := by
    apply fit y
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,rfl⟩,hi⟩
  let J (y : Row I s) := (K y).image pos
  let A := Finset.univ.image J
  have inA (y) : J y ∈ A := Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
  have small : ∀ E ∈ A, E.card ≤ k := by
    intro E he
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.card_image_le.trans (size y)
  have bound : A.card ≤ (Fintype.card I*s+1)^k := by
    simpa [Fintype.card_prod] using ThresholdProduct.small_key_count A small
  have exists_i (E : ↥A) : ∃ i ∈ U, ∀ p ∈ E.val, p.1 ≠ i ∧ ¬ R p.1 i := by
    have hsub : E.val.image Prod.fst ⊆ U := by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨y,_,hy⟩ := Finset.mem_image.mp E.property
      rw [← hy] at hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp (hk y hz)).2
    obtain ⟨i,hi,hh⟩ := hu _ hsub (Finset.card_image_le.trans (small _ E.property))
    exact ⟨i,hi,fun p hp => hh _ (Finset.mem_image_of_mem _ hp)⟩
  choose miss hu' hm' using exists_i
  let key (y : Row I s) : ↥A := ⟨J y,inA y⟩
  let code (u : Row I s × (Fin s → Bool)) : ↥A × Fin B × Row I s :=
    (key u.1,b u.1,fun j => if j = miss (key u.1) then u.2 else u.1 j)
  have inj : Function.Injective code := by
    rintro ⟨y,v⟩ ⟨w,z⟩ he
    simp only [code,Prod.mk.injEq] at he
    obtain ⟨he,hb,hh⟩ := he
    rw [← he] at hh
    have rest : ∀ j, j ≠ miss (key y) → y j = w j := by
      intro j hj
      simpa only [ite_eq_right hj] using congrFun hh j
    have hk : K y = K w := by
      calc
        K y = (key y).val.image (exampleAt R y) := as_image R (sub y)
        _ = (key y).val.image (exampleAt R w) := same_key R rest (hm' (key y))
        _ = K w := by rw [he]; exact (as_image R (sub w)).symm
    have hf := eval y _ (hu' (key y))
    rw [hk,hb] at hf
    exact Prod.ext (recover R _ rest hf (eval w _ (hu' (key y)))) (by
      simpa only [ite_true] using congrFun hh (miss (key y)))
  have hc := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin,Fintype.card_fun (α := Fin s) (β := Bool),
    Fintype.card_bool,Fintype.card_fin,mul_comm (Fintype.card (Row I s)),← mul_assoc] at hc
  have hp : 0 < Fintype.card (Row I s) := Fintype.card_pos
  exact (Nat.le_of_mul_le_mul_right hc hp).trans (Nat.mul_le_mul_right B bound)

#print axioms tradeoff

/-- A retained example reveals its own bit and every bit in its view. -/
def tells (z : Point I s × Bool) (p : I × Fin s) (c : Bool) : Prop :=
  (pos z = p ∧ z.2 = c) ∨ (visible R (pos z) p ∧ z.1.2 p.1 p.2 = c)

lemma sound {y : Row I s} {z : Point I s × Bool} (h : z ∈ sample R y)
    {p : I × Fin s} {c : Bool} (ht : tells R z p c) : y p.1 p.2 = c := by
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
  rcases ht with ⟨he,hc⟩ | ⟨hv,hc⟩
  · change q = p at he
    subst q
    exact hc
  exact (ite_eq_left hv).symm.trans hc

noncomputable def decoder (K : Sample (Point I s)) (x : Point I s) : Bool :=
  decide (∃ z ∈ K, tells R z x.1 true)

/-- Keep the latest observed position in each selected block. -/
theorem upper (hb : Budget R k) (hB : 0 < B) : Scheme (partials (s := s) R) k B := by
  refine ⟨fun K _ => decoder R K,?_⟩
  rintro S ⟨y,hs⟩
  let U := S.image fun z => (pos z).1
  obtain ⟨E,he,hk,hd⟩ := hb U
  have pick (j : ↥E) : ∃ z ∈ S, (pos z).1 = j.val ∧
      ∀ w ∈ S, (pos w).1 = j.val → (pos w).2 ≤ (pos z).2 := by
    let A := S.filter fun z => (pos z).1 = j.val
    have ha : A.Nonempty := by
      obtain ⟨w,hw,hw'⟩ := Finset.mem_image.mp (he j.property)
      exact ⟨w,Finset.mem_filter.mpr ⟨hw,hw'⟩⟩
    obtain ⟨z,hz,hm⟩ := Finset.exists_max_image A (fun w => (pos w).2) ha
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    exact ⟨z,h1,h2,fun w hw hw' => hm w (Finset.mem_filter.mpr ⟨hw,hw'⟩)⟩
  choose t ht hj hmax using pick
  let K := Finset.univ.image t
  have sub : K ⊆ S := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ht j
  refine ⟨K,sub,Finset.card_image_le.trans (by simpa using hk),⟨0,hB⟩,?_⟩
  intro x c hx
  have val := ((mem_sample R).mp (hs hx)).2
  cases c with
  | false =>
    apply decide_eq_false
    rintro ⟨z,hz,hc⟩
    exact Bool.false_ne_true (val.symm.trans (sound R (hs (sub hz)) hc))
  | true =>
    apply decide_eq_true
    obtain ⟨j,hj',hsee⟩ := hd x.1.1 (Finset.mem_image.mpr ⟨(x,true),hx,rfl⟩)
    let a : ↥E := ⟨j,hj'⟩
    have heq : (pos (t a)).1 = j := hj a
    have knows : pos (t a) = x.1 ∨ visible R (pos (t a)) x.1 := by
      by_cases e : j = x.1.1
      · have hle : x.1.2 ≤ (pos (t a)).2 := hmax a _ hx e.symm
        rcases hle.eq_or_lt with h|h
        · exact Or.inl (Prod.ext (heq.trans e) h.symm)
        exact Or.inr (by simp only [visible,ite_eq_left (heq.trans e)]; exact h)
      exact Or.inr (by simp only [visible,heq,ite_eq_right e]; exact hsee.resolve_left e)
    refine ⟨t a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_⟩
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp (hs (ht a))
    rw [← hp] at knows ⊢
    rcases knows with he'|hv
    · change p = x.1 at he'
      subst p
      exact Or.inl ⟨rfl,val⟩
    exact Or.inr ⟨hv,(ite_eq_left hv).trans val⟩

theorem exact_budget (hB : 0 < B) (hl : (Fintype.card I*s+1)^k * B < 2^s) :
    Scheme (partials (s := s) R) k B ↔ Budget R k := by
  refine ⟨fun h => ?_,fun h => upper R h hB⟩
  by_contra hb
  exact hl.not_ge (tradeoff R hb h)

#print axioms exact_budget

abbrev V (k : ℕ) := Fin (k*k+1) × {S : Finset (Fin (k*k+1)) // S.card ≤ k}

def graph (j i : V k) : Prop := i.1 ∈ j.2.val ∨ j.1 ∉ i.2.val

lemma complete (i j : V k) : graph i j ∨ graph j i := by
  by_cases h : j.1 ∈ i.2.val
  · exact Or.inl (Or.inl h)
  exact Or.inr (Or.inr h)

theorem hard (k : ℕ) : ¬ Budget (graph (k := k)) k := by
  intro h
  obtain ⟨E,_,hc,hd⟩ := h Finset.univ
  let M := E.biUnion fun j => j.2.val
  have hm : M.card ≤ k*k :=
    (Finset.card_biUnion_le_card_mul E (fun j => j.2.val) k
      (fun j _ => j.2.property)).trans (Nat.mul_le_mul_right _ hc)
  have lt : M.card < (Finset.univ : Finset (Fin (k*k+1))).card := by simpa using hm
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  let i : V k := (x,⟨E.image Prod.fst,Finset.card_image_le.trans hc⟩)
  obtain ⟨j,hj,hj'⟩ := hd i (Finset.mem_univ _)
  have h1 : j.1 ∈ i.2.val := Finset.mem_image_of_mem _ hj
  have h2 : i.1 ∉ j.2.val := fun hmem => hx (Finset.mem_biUnion.mpr ⟨j,hj,hmem⟩)
  rcases hj' with e|(he|he)
  · rw [e] at h1 h2
    exact h2 h1
  · exact h2 he
  exact he h1

lemma large_block (t k B : ℕ) : ∃ s : ℕ, (t*s+1)^k * B < 2^s := by
  have sq (n : ℕ) : (n+4)^2 ≤ 2^(n+4) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n.succ+4 = (n+4)+1 by omega,pow_succ 2,add_sq]
      have hx : (n+4)*4 ≤ (n+4)^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
  let m := (t+1)*k + k + B + 4
  refine ⟨2^m,?_⟩
  have hp : 0 < 2^m := by positivity
  have small : t*2^m+1 ≤ 2^(t+1+m) := by
    rw [pow_add 2 (t+1) m]
    exact (show t*2^m+1 ≤ (t+1)*2^m by rw [add_mul,one_mul]; omega).trans
      (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
  have ex : (t+1+m)*k+B < 2^m := by
    have hm : m*k+m ≤ m^2 := by
      rw [pow_two,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by unfold m; omega)
    have he : m^2 ≤ 2^m := sq ((t+1)*k+k+B)
    rw [add_mul (t+1) m k]
    exact lt_of_lt_of_le (show (t+1)*k+m*k+B < m*k+m by unfold m; omega) (hm.trans he)
  calc
    _ ≤ (2^(t+1+m))^k * 2^B :=
      Nat.mul_le_mul (Nat.pow_le_pow_left small k) Nat.lt_two_pow_self.le
    _ = 2^((t+1+m)*k+B) := by rw [pow_add 2 ((t+1+m)*k) B,pow_mul]
    _ < _ := pow_lt_pow_right₀ (by decide) ex

/-- No fixed number of retained points and no fixed finite alphabet
suffice on all hereditary partial families, even at partial VC one. -/
theorem unbounded (k B : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (P : Sample X → Prop),
      (∀ S T, P S → T ⊆ S → P T) ∧ (∀ S, P S → ∃ f, Fits f S) ∧
      PartialVCOne P ∧ ¬ Scheme P k B := by
  obtain ⟨s,hs⟩ := large_block (Fintype.card (V k)) k B
  refine ⟨Point (V k) s,inferInstance,partials graph,?_,fun _ => consistent graph,
    low graph (fun i j _ => complete i j),fun h => hs.not_ge (tradeoff graph (hard k) h)⟩
  rintro S T ⟨y,h⟩ ht
  exact ⟨y,ht.trans h⟩

/-- If an ambient total class realizes all these partial samples, it
inherits their lower bound on the size of ordinary compression. -/
theorem ambient {P : Sample X → Prop} {H : Set (X → Bool)}
    (hp : ¬ Scheme P k 1) (he : ∀ S, P S → Realizable H S) : ¬ Compressible H k := by
  rintro ⟨enc,dec,h⟩
  apply hp
  refine ⟨fun K _ => dec K,?_⟩
  intro S hs
  obtain ⟨hk,hc,hf⟩ := h S (he S hs)
  exact ⟨enc S,hk,hc,0,hf⟩

#print axioms unbounded
#print axioms ambient

end SampleCompression.SeedResearch.HiddenBlock
