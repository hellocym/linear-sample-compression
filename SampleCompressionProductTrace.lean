import SampleCompressionSelectablePullback

/-! SC06-E: independent products on disjoint coordinate sets preserve
selectable weak-trace budgets additively. Both the trace representatives
and their integer weak laws are assembled as exact Cartesian products. -/
namespace SampleCompression.SeedResearch
universe u v
variable {X : Type u} {Y : Type v}

def ProductClass (H : Set (X → Bool)) (G : Set (Y → Bool)) : Set (X ⊕ Y → Bool) :=
  {f | ∃ a ∈ H, ∃ b ∈ G, f = Sum.elim a b}

def leftOpt (p : (X ⊕ Y) × Bool) : Option (X×Bool) :=
  match p.1 with
  | Sum.inl x => some (x,p.2)
  | Sum.inr _ => none

def rightOpt (p : (X ⊕ Y) × Bool) : Option (Y×Bool) :=
  match p.1 with
  | Sum.inl _ => none
  | Sum.inr y => some (y,p.2)

def leftSample (S : Sample (X ⊕ Y)) : Sample X :=
  S.filterMap leftOpt (by
    rintro ⟨a,b⟩ ⟨a',b'⟩ p hp hp'
    cases a <;> cases a' <;> simp [leftOpt] at hp hp' ⊢
    exact Prod.mk.inj (hp.trans hp'.symm))

def rightSample (S : Sample (X ⊕ Y)) : Sample Y :=
  S.filterMap rightOpt (by
    rintro ⟨a,b⟩ ⟨a',b'⟩ p hp hp'
    cases a <;> cases a' <;> simp [rightOpt] at hp hp' ⊢
    exact Prod.mk.inj (hp.trans hp'.symm))

lemma leftSample_mem {S : Sample (X ⊕ Y)} {p : X×Bool} :
    p ∈ leftSample S ↔ (Sum.inl p.1,p.2) ∈ S := by
  constructor
  · intro hp
    obtain ⟨⟨q,b⟩,hq,he⟩ := (Finset.mem_filterMap _).mp hp
    cases q with
    | inl x =>
      simp [leftOpt] at he
      rw [← he]
      exact hq
    | inr y => simp [leftOpt] at he
  · intro hp
    exact (Finset.mem_filterMap _).mpr ⟨(Sum.inl p.1,p.2),hp,by cases p; rfl⟩

lemma rightSample_mem {S : Sample (X ⊕ Y)} {p : Y×Bool} :
    p ∈ rightSample S ↔ (Sum.inr p.1,p.2) ∈ S := by
  constructor
  · intro hp
    obtain ⟨⟨q,b⟩,hq,he⟩ := (Finset.mem_filterMap _).mp hp
    cases q with
    | inl x => simp [rightOpt] at he
    | inr y =>
      simp [rightOpt] at he
      rw [← he]
      exact hq
  · intro hp
    exact (Finset.mem_filterMap _).mpr ⟨(Sum.inr p.1,p.2),hp,by cases p; rfl⟩

def leftEmbed : (X×Bool) ↪ ((X ⊕ Y)×Bool) :=
  ⟨fun p => (Sum.inl p.1,p.2),by
    intro a b h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (congrArg (fun p : (X ⊕ Y)×Bool => p.2) h)⟩

def rightEmbed : (Y×Bool) ↪ ((X ⊕ Y)×Bool) :=
  ⟨fun p => (Sum.inr p.1,p.2),by
    intro a b h
    exact Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (congrArg (fun p : (X ⊕ Y)×Bool => p.2) h)⟩

noncomputable def mergeSamples (L : Sample X) (R : Sample Y) : Sample (X ⊕ Y) :=
  by classical exact L.map leftEmbed ∪ R.map rightEmbed

lemma merge_left (L : Sample X) (R : Sample Y) : leftSample (mergeSamples L R) = L := by
  classical
  ext p
  rw [leftSample_mem]
  unfold mergeSamples
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
      have hqp : q=p := leftEmbed.injective (show leftEmbed q = leftEmbed p from he)
      rwa [hqp] at hq
    · obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
      have hh := congrArg Prod.fst he
      simp [rightEmbed] at hh
  · intro hp
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)

lemma merge_right (L : Sample X) (R : Sample Y) : rightSample (mergeSamples L R) = R := by
  classical
  ext p
  rw [rightSample_mem]
  unfold mergeSamples
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
      have hh := congrArg Prod.fst he
      simp [leftEmbed] at hh
    · obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
      have hqp : q=p := rightEmbed.injective (show rightEmbed q = rightEmbed p from he)
      rwa [hqp] at hq
  · intro hp
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)

lemma merge_subset {L : Sample X} {R : Sample Y} {S : Sample (X ⊕ Y)}
    (hL : L ⊆ leftSample S) (hR : R ⊆ rightSample S) : mergeSamples L R ⊆ S := by
  classical
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact leftSample_mem.mp (hL hq)
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact rightSample_mem.mp (hR hq)

lemma merge_card (L : Sample X) (R : Sample Y) :
    (mergeSamples L R).card ≤ L.card+R.card := by
  classical
  unfold mergeSamples
  exact (Finset.card_union_le _ _).trans_eq (by simp)

lemma product_trace_iff (K : Sample (X ⊕ Y)) {a a' : X→Bool} {b b' : Y→Bool} :
    correctPoints (Sum.elim a b) K = correctPoints (Sum.elim a' b') K ↔
      correctPoints a (leftSample K) = correctPoints a' (leftSample K) ∧
      correctPoints b (rightSample K) = correctPoints b' (rightSample K) := by
  classical
  constructor
  · intro he
    constructor
    · apply trace_agree_of_point_agree
      intro p hp
      exact trace_eq_label (X := X ⊕ Y) (f := Sum.elim a b) (g := Sum.elim a' b') he (leftSample_mem.mp hp)
    · apply trace_agree_of_point_agree
      intro p hp
      exact trace_eq_label (X := X ⊕ Y) (f := Sum.elim a b) (g := Sum.elim a' b') he (rightSample_mem.mp hp)
  · rintro ⟨hL,hR⟩
    apply trace_agree_of_point_agree
    rintro ⟨x,c⟩ hp
    cases x with
    | inl x =>
      exact trace_eq_label (f := a) (g := a') hL (leftSample_mem.mpr hp : (x,c) ∈ leftSample K)
    | inr y =>
      exact trace_eq_label (f := b) (g := b') hR (rightSample_mem.mpr hp : (y,c) ∈ rightSample K)

def elimPair : ((X→Bool)×(Y→Bool)) → (X ⊕ Y→Bool) :=
  fun p => Sum.elim p.1 p.2

lemma elimPair_injective : Function.Injective (@elimPair X Y) := by
  intro p q he
  apply Prod.ext
  · funext x
    exact congrFun he (Sum.inl x)
  · funext y
    exact congrFun he (Sum.inr y)

noncomputable def productPool (P : Sample X → Finset (X→Bool))
    (Q : Sample Y → Finset (Y→Bool)) (K : Sample (X ⊕ Y)) : Finset (X ⊕ Y→Bool) :=
  by classical exact ((P (leftSample K)).product (Q (rightSample K))).image elimPair

theorem productPool_is_system {H : Set (X→Bool)} {G : Set (Y→Bool)}
    {P : Sample X → Finset (X→Bool)} {Q : Sample Y → Finset (Y→Bool)}
    (hP : IsTraceSystem H P) (hQ : IsTraceSystem G Q) :
    IsTraceSystem (ProductClass H G) (productPool P Q) := by
  classical
  intro K
  refine ⟨?_,?_,?_⟩
  · intro f hf
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨a,(hP (leftSample K)).1 (Finset.mem_product.mp hab).1,b,
      (hQ (rightSample K)).1 (Finset.mem_product.mp hab).2,rfl⟩
  · rintro f ⟨a,ha,b,hb,rfl⟩
    obtain ⟨a',ha',he⟩ := (hP (leftSample K)).2.1 a ha
    obtain ⟨b',hb',hf⟩ := (hQ (rightSample K)).2.1 b hb
    exact ⟨Sum.elim a' b',Finset.mem_image.mpr ⟨(a',b'),Finset.mem_product.mpr ⟨ha',hb'⟩,rfl⟩,
      (product_trace_iff K).mpr ⟨he,hf⟩⟩
  · intro f hf g hg he
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨a',b'⟩,hab',rfl⟩ := Finset.mem_image.mp hg
    have h := (product_trace_iff K).mp he
    have h1 := (hP (leftSample K)).2.2 (Finset.mem_product.mp hab).1 (Finset.mem_product.mp hab').1 h.1
    have h2 := (hQ (rightSample K)).2.2 (Finset.mem_product.mp hab).2 (Finset.mem_product.mp hab').2 h.2
    rw [show (a,b)=(a',b') from Prod.ext h1 h2]

noncomputable def mergePools (C : Finset (X→Bool)) (D : Finset (Y→Bool)) : Finset (X ⊕ Y→Bool) :=
  by classical exact (C.product D).image elimPair

/-- Integer product weights preserve the 3/4 pointwise agreement law. -/
theorem product_weakLaw {C : Finset (X→Bool)} {D : Finset (Y→Bool)} {S : Sample (X ⊕ Y)}
    (hC : WeakLaw C (leftSample S)) (hD : WeakLaw D (rightSample S)) :
    WeakLaw (mergePools C D) S := by
  classical
  unfold mergePools
  obtain ⟨w,hw,hwp⟩ := hC
  obtain ⟨v,hv,hvp⟩ := hD
  let weight (f : X⊕Y→Bool) : ℕ := w (fun x => f (Sum.inl x)) * v (fun y => f (Sum.inr y))
  have hsum (A : Finset (X→Bool)) (B : Finset (Y→Bool)) :
      (∑ f ∈ (A.product B).image elimPair, weight f) =
        (∑ a ∈ A, w a) * (∑ b ∈ B,v b) := by
    rw [Finset.sum_image elimPair_injective.injOn,Finset.product_eq_sprod,Finset.sum_product]
    simp only [weight,elimPair,Sum.elim_inl,Sum.elim_inr]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
  refine ⟨weight,?_,?_⟩
  · rw [hsum]
    exact Nat.mul_pos hw hv
  · rintro ⟨x,c⟩ hp
    rw [hsum]
    cases x with
    | inl x =>
      have he : (((C.product D).image elimPair).filter fun f => f (Sum.inl x)=c) =
          ((C.filter (fun a => a x=c)).product D).image elimPair := by
        ext f
        constructor
        · intro hf
          obtain ⟨hfP,hfc⟩ := Finset.mem_filter.mp hf
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hfP
          exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hab).1,hfc⟩,(Finset.mem_product.mp hab).2⟩,rfl⟩
        · intro hf
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
          obtain ⟨haC,hac⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨haC,hb⟩,rfl⟩,hac⟩
      change 3*((∑ a ∈ C,w a)*(∑ b ∈ D,v b)) ≤ 4*(∑ f ∈ (((C.product D).image elimPair).filter fun f => f (Sum.inl x)=c),weight f)
      rw [he,hsum]
      have hh := hwp (x,c) (leftSample_mem.mpr hp)
      calc
        _ = (3*(∑ a ∈ C,w a))*(∑ b ∈ D,v b) := by ring
        _ ≤ (4*(∑ a ∈ C.filter (fun a => a x=c),w a))*(∑ b ∈ D,v b) := Nat.mul_le_mul_right _ hh
        _ = _ := by ring
    | inr y =>
      have he : (((C.product D).image elimPair).filter fun f => f (Sum.inr y)=c) =
          (C.product (D.filter (fun b => b y=c))).image elimPair := by
        ext f
        constructor
        · intro hf
          obtain ⟨hfP,hfc⟩ := Finset.mem_filter.mp hf
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hfP
          exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨(Finset.mem_product.mp hab).1,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hab).2,hfc⟩⟩,rfl⟩
        · intro hf
          obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
          obtain ⟨hbD,hbc⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hbD⟩,rfl⟩,hbc⟩
      change 3*((∑ a ∈ C,w a)*(∑ b ∈ D,v b)) ≤ 4*(∑ f ∈ (((C.product D).image elimPair).filter fun f => f (Sum.inr y)=c),weight f)
      rw [he,hsum]
      have hh := hvp (y,c) (rightSample_mem.mpr hp)
      calc
        _ = (∑ a ∈ C,w a)*(3*(∑ b ∈ D,v b)) := by ring
        _ ≤ (∑ a ∈ C,w a)*(4*(∑ b ∈ D.filter (fun b => b y=c),v b)) := Nat.mul_le_mul_left _ hh
        _ = _ := by ring

theorem selectable_trace_product {H : Set (X→Bool)} {G : Set (Y→Bool)} {r t : ℕ}
    (hH : SelectableWeakTrace H r) (hG : SelectableWeakTrace G t) :
    SelectableWeakTrace (ProductClass H G) (r+t) := by
  classical
  obtain ⟨P,hP,hPH⟩ := hH
  obtain ⟨Q,hQ,hQG⟩ := hG
  refine ⟨productPool P Q,productPool_is_system hP hQ,?_⟩
  rintro S ⟨f,⟨a,ha,b,hb,rfl⟩,hfit⟩
  have hL : Realizable H (leftSample S) :=
    ⟨a,ha,fun x y hp => hfit (Sum.inl x) y (leftSample_mem.mp hp)⟩
  have hR : Realizable G (rightSample S) :=
    ⟨b,hb,fun x y hp => hfit (Sum.inr x) y (rightSample_mem.mp hp)⟩
  obtain ⟨L,hLsub,hLc,hlaw⟩ := hPH _ hL
  obtain ⟨R,hRsub,hRc,hrlaw⟩ := hQG _ hR
  let K := mergeSamples L R
  refine ⟨K,merge_subset hLsub hRsub,(merge_card L R).trans (Nat.add_le_add hLc hRc),?_⟩
  have he : productPool P Q K = ((P L).product (Q R)).image elimPair := by
    simp [K,productPool,merge_left,merge_right]
  rw [he]
  exact product_weakLaw hlaw hrlaw

#print axioms productPool_is_system
#print axioms product_weakLaw
#print axioms selectable_trace_product

/-- Coordinate projections of finite sets, retaining the disjoint-domain
decomposition used by the product VC-dimension argument. -/
def leftPart (A : Finset (X⊕Y)) : Finset X :=
  A.filterMap (fun x => match x with | Sum.inl a => some a | Sum.inr _ => none)
    (by intro a b c ha hb; cases a <;> cases b <;> simp_all)

def rightPart (A : Finset (X⊕Y)) : Finset Y :=
  A.filterMap (fun x => match x with | Sum.inl _ => none | Sum.inr b => some b)
    (by intro a b c ha hb; cases a <;> cases b <;> simp_all)

lemma leftPart_mem {A : Finset (X⊕Y)} {x : X} :
    x ∈ leftPart A ↔ Sum.inl x ∈ A := by
  constructor
  · intro hx
    obtain ⟨a,ha,he⟩ := (Finset.mem_filterMap _).mp hx
    cases a with
    | inl a => simp at he; rwa [he] at ha
    | inr b => simp at he
  · intro hx
    exact (Finset.mem_filterMap _).mpr ⟨Sum.inl x,hx,rfl⟩

lemma rightPart_mem {A : Finset (X⊕Y)} {y : Y} :
    y ∈ rightPart A ↔ Sum.inr y ∈ A := by
  constructor
  · intro hy
    obtain ⟨a,ha,he⟩ := (Finset.mem_filterMap _).mp hy
    cases a with
    | inl a => simp at he
    | inr b => simp at he; rwa [he] at ha
  · intro hy
    exact (Finset.mem_filterMap _).mpr ⟨Sum.inr y,hy,rfl⟩

def inlEmbedding : X ↪ X⊕Y := ⟨Sum.inl,Sum.inl_injective⟩
def inrEmbedding : Y ↪ X⊕Y := ⟨Sum.inr,Sum.inr_injective⟩

lemma part_card_sum (A : Finset (X⊕Y)) :
    A.card = (leftPart A).card+(rightPart A).card := by
  classical
  let L : Finset (X⊕Y) := (leftPart A).map inlEmbedding
  let R : Finset (X⊕Y) := (rightPart A).map inrEmbedding
  have he : L∪R=A := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
        exact leftPart_mem.mp ha
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hx
        exact rightPart_mem.mp hb
    · intro hx
      cases x with
      | inl a => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a,leftPart_mem.mpr hx,rfl⟩)
      | inr b => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b,rightPart_mem.mpr hx,rfl⟩)
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hp
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hq
    have hh : Sum.inl a = Sum.inr b := ha.trans hb.symm
    contradiction
  calc
    A.card = (L∪R).card := congrArg Finset.card he.symm
    _ = (leftPart A).card+(rightPart A).card := by rw [Finset.card_union_of_disjoint hd]; simp [L,R]

/-- VC upper bounds add across the disjoint product. -/
theorem product_vcAtMost {H : Set (X→Bool)} {G : Set (Y→Bool)} {d e : ℕ}
    (hH : VCAtMost H d) (hG : VCAtMost G e) : VCAtMost (ProductClass H G) (d+e) := by
  classical
  intro A hA
  have hL : Shatters H (leftPart A) := by
    intro b
    obtain ⟨f,⟨a,ha,c,hc,rfl⟩,hfit⟩ := hA (Sum.elim b (fun _ => false))
    exact ⟨a,ha,fun x hx => hfit (Sum.inl x) (leftPart_mem.mp hx)⟩
  have hR : Shatters G (rightPart A) := by
    intro b
    obtain ⟨f,⟨a,ha,c,hc,rfl⟩,hfit⟩ := hA (Sum.elim (fun _ => false) b)
    exact ⟨c,hc,fun y hy => hfit (Sum.inr y) (rightPart_mem.mp hy)⟩
  rw [part_card_sum A]
  exact Nat.add_le_add (hH _ hL) (hG _ hR)

/-- Likewise a pair of shattered sets gives an independent shattered union. -/
theorem product_shatters {H : Set (X→Bool)} {G : Set (Y→Bool)}
    {A : Finset X} {B : Finset Y} (hA : Shatters H A) (hB : Shatters G B) :
    Shatters (ProductClass H G)
      (by classical exact A.map inlEmbedding ∪ B.map inrEmbedding) := by
  classical
  intro lab
  obtain ⟨a,ha,haf⟩ := hA (fun x => lab (Sum.inl x))
  obtain ⟨b,hb,hbf⟩ := hB (fun y => lab (Sum.inr y))
  refine ⟨Sum.elim a b,⟨a,ha,b,hb,rfl⟩,?_⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact haf x hx
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    exact hbf y hy

theorem vcOne_selectable [Fintype X] {H : Set (X→Bool)} (hH : VCAtMost H 1) :
    SelectableWeakTrace H 4 :=
  ⟨tracePool H,tracePool_is_system H,fun _ hS => vcOne_weak_trace hH (tracePool_is_system H) hS⟩

/-- The product of two VC<=1 classes admits a weak trace seed of at most
eight points, and its VC dimension is at most two. Iterating the additive
product theorem yields the corresponding bound for independent factors. -/
theorem two_vcOne_product [Fintype X] [Fintype Y] {H : Set (X→Bool)} {G : Set (Y→Bool)}
    (hH : VCAtMost H 1) (hG : VCAtMost G 1) :
    VCAtMost (ProductClass H G) 2 ∧ SelectableWeakTrace (ProductClass H G) 8 :=
  ⟨product_vcAtMost hH hG,selectable_trace_product (vcOne_selectable hH) (vcOne_selectable hG)⟩

#print axioms product_vcAtMost
#print axioms product_shatters
#print axioms two_vcOne_product

end SampleCompression.SeedResearch

