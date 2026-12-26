import SampleCompressionCombinatorial
import Mathlib.Data.Finset.Sum

/-! Compressed messages can identify many consecutive routing decisions.
Only real branching costs extra points. The decoder does not receive
a decomposition, the budget, or an ordering of the retained labels. -/
namespace SampleCompression.SeedResearch.PathReuse
open scoped Classical
variable {X Y : Type} {a b k l : ℕ}

abbrev Decoder (X : Type) := Sample X → X → Bool

/-- A singleton message is reserved for singleton samples. -/
def Good (S K : Sample X) (k : ℕ) : Prop :=
  K ⊆ S ∧ K.card ≤ 2*k ∧ min 2 S.card ≤ K.card

def Codes (D : Decoder X) (f : X → Bool) (k : ℕ) : Prop :=
  ∀ S, Fits f S → ∃ K, Good S K k ∧ Fits (D K) S

def left (S : Sample (X ⊕ Y)) : Sample X :=
  (S.map (Equiv.sumProdDistrib X Y Bool).toEmbedding).toLeft

def right (S : Sample (X ⊕ Y)) : Sample Y :=
  (S.map (Equiv.sumProdDistrib X Y Bool).toEmbedding).toRight

def pack (K : Sample X) (L : Sample Y) : Sample (X ⊕ Y) :=
  (K.disjSum L).map (Equiv.sumProdDistrib X Y Bool).symm.toEmbedding

lemma unpack (K : Sample X) (L : Sample Y) :
    (pack K L).map (Equiv.sumProdDistrib X Y Bool).toEmbedding = K.disjSum L := by
  ext p
  simp only [pack,Finset.mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]

lemma split_card (S : Sample (X ⊕ Y)) : S.card = (left S).card + (right S).card := by
  unfold left right
  rw [Finset.card_toLeft_add_card_toRight,Finset.card_map]

lemma pack_good {S : Sample (X ⊕ Y)} {K : Sample X} {L : Sample Y}
    (hk : K ⊆ left S) (hl : L ⊆ right S)
    (h1 : K.card + L.card ≤ 2*k)
    (h2 : min 2 ((left S).card + (right S).card) ≤ K.card + L.card) :
    Good S (pack K L) k := by
  have sub : pack K L ⊆ S := by
    rw [← Finset.map_subset_map (f := (Equiv.sumProdDistrib X Y Bool).toEmbedding),
      unpack, Finset.disjSum_subset]
    exact ⟨hk,hl⟩
  have hc : (pack K L).card = K.card + L.card := by
    rw [pack,Finset.card_map,Finset.card_disjSum]
  exact ⟨sub,hc.le.trans h1,by rw [hc,split_card S]; exact h2⟩

lemma split_fits (f : X → Bool) (g : Y → Bool) (S : Sample (X ⊕ Y)) :
    Fits (Sum.elim f g) S ↔ Fits f (left S) ∧ Fits g (right S) := by
  have hl (x : X) (c : Bool) : (x,c) ∈ left S ↔ (Sum.inl x,c) ∈ S := by
    rw [left,Finset.mem_toLeft,Finset.mem_map_equiv]
    rfl
  have hr (y : Y) (c : Bool) : (y,c) ∈ right S ↔ (Sum.inr y,c) ∈ S := by
    rw [right,Finset.mem_toRight,Finset.mem_map_equiv]
    rfl
  refine ⟨fun h => ⟨fun x c hx => h _ _ ((hl x c).mp hx),
    fun y c hy => h _ _ ((hr y c).mp hy)⟩,?_⟩
  rintro ⟨h,g'⟩ (x|y) c hc
  · exact h x c ((hl _ _).mpr hc)
  exact g' y c ((hr _ _).mpr hc)

noncomputable def readBit (K : Sample X) : Bool :=
  decide (∃ x, (x,true) ∈ K)

@[simp] lemma bit_singleton (x : X) (c : Bool) : readBit {(x,c)} = c := by
  cases c <;> simp [readBit]

/-- The empty child receives its designated default. If each side has
one point, each child receives the constant given by its point. -/
noncomputable def part (u : Bool) (D : Decoder X) (K : Sample X) (n : ℕ) : X → Bool :=
  if K.card = 0 then fun _ => u
  else if K.card = 1 ∧ n = 1 then fun _ => readBit K else D K

noncomputable def join (u v : Bool) (D : Decoder X) (E : Decoder Y) : Decoder (X ⊕ Y) :=
  fun S => Sum.elim (part u D (left S) (right S).card) (part v E (right S) (left S).card)

lemma join_fits {u v : Bool} {D : Decoder X} {E : Decoder Y} {S : Sample (X ⊕ Y)}
    {K : Sample X} {L : Sample Y}
    (hx : Fits (part u D K L.card) (left S))
    (hy : Fits (part v E L K.card) (right S)) :
    Fits (join u v D E (pack K L)) S := by
  unfold join left right
  rw [unpack,Finset.toLeft_disjSum,Finset.toRight_disjSum,split_fits]
  exact ⟨hx,hy⟩

lemma part_fits {D : Decoder X} {K S : Sample X} (h : Good S K k)
    (hf : Fits (D K) S) (u : Bool) (n : ℕ) : Fits (part u D K n) S := by
  obtain ⟨hs,_,hm⟩ := h
  unfold part
  split
  · have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he,Fits]
  split
  · rename_i he
    have eq := Finset.eq_of_subset_of_card_le hs (by omega)
    obtain ⟨⟨x,c⟩,hx⟩ := Finset.card_eq_one.mp he.1
    rw [← eq,hx,bit_singleton]
    intro z d hd
    exact (Prod.mk.inj (Finset.mem_singleton.mp hd)).2.symm
  exact hf

theorem parallel {D : Decoder X} {E : Decoder Y} {f : X → Bool} {g : Y → Bool}
    (hf : Codes D f k) (hg : Codes E g l) (u v : Bool) :
    Codes (join u v D E) (Sum.elim f g) (k+l) := by
  intro S hs
  obtain ⟨hs1,hs2⟩ := (split_fits _ _ _).mp hs
  obtain ⟨K,hk,hx⟩ := hf _ hs1
  obtain ⟨L,hl,hy⟩ := hg _ hs2
  refine ⟨pack K L,?_,join_fits (part_fits hk hx _ _) (part_fits hl hy _ _)⟩
  obtain ⟨h1,h2,h3⟩ := hk
  obtain ⟨h4,h5,h6⟩ := hl
  exact pack_good h1 h4 (by omega) (by omega)

def Flat (S : Sample X) : Prop := ∃ c : Bool, Fits (fun _ => c) S

lemma flat_small {S : Sample X} (h : S.card ≤ 1) : Flat S := by
  by_cases he : S.Nonempty
  · obtain ⟨⟨x,c⟩,hx⟩ := Finset.card_eq_one.mp (le_antisymm h (Finset.card_pos.mpr he))
    refine ⟨c,?_⟩
    rw [hx]
    exact fun _ _ hy => (Prod.mk.inj (Finset.mem_singleton.mp hy)).2.symm
  exact ⟨false,by simp [Fits,Finset.not_nonempty_iff_eq_empty.mp he]⟩

lemma flat_bit {S : Sample X} (hs : Flat S) {x : X} {c : Bool} (hx : (x,c) ∈ S) :
    Fits (fun _ => c) S := by
  obtain ⟨b,hb⟩ := hs
  exact fun y a hy => (hb x c hx).symm.trans (hb y a hy)

lemma two_constants {S : Sample (X ⊕ Y)} (u v : Bool) (D : Decoder X) (E : Decoder Y)
    (hk : 0 < k) (hl : Flat (left S)) (hr : Flat (right S))
    (hx : (left S).Nonempty) (hy : (right S).Nonempty) :
    ∃ K, Good S K k ∧ Fits (join u v D E K) S := by
  obtain ⟨⟨x,c⟩,hx⟩ := hx
  obtain ⟨⟨y,d⟩,hy⟩ := hy
  refine ⟨pack {(x,c)} {(y,d)},pack_good (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_subset_iff.mpr hy) (by simp; omega) (by simp),join_fits ?_ ?_⟩
  · simpa [part] using flat_bit hl hx
  simpa [part] using flat_bit hr hy

lemma reuse_left {S : Sample (X ⊕ Y)} {D : Decoder X} (E : Decoder Y) (u v : Bool)
    {K : Sample X} (hk : Good (left S) K k) (hx : Fits (D K) (left S))
    (hy : Fits (fun _ => v) (right S)) (hc : (right S).card = 0 ∨ 2 ≤ K.card) :
    ∃ U, Good S U k ∧ Fits (join u v D E U) S := by
  refine ⟨pack K ∅,?_,join_fits (part_fits hk hx _ _) (by simpa [part] using hy)⟩
  obtain ⟨h1,h2,h3⟩ := hk
  exact pack_good h1 (Finset.empty_subset _) (by simp [h2]) (by rw [Finset.card_empty]; omega)

lemma reuse_right {S : Sample (X ⊕ Y)} {E : Decoder Y} (D : Decoder X) (u v : Bool)
    {K : Sample Y} (hk : Good (right S) K k) (hy : Fits (E K) (right S))
    (hx : Fits (fun _ => u) (left S)) (hc : (left S).card = 0 ∨ 2 ≤ K.card) :
    ∃ U, Good S U k ∧ Fits (join u v D E U) S := by
  refine ⟨pack ∅ K,?_,join_fits (by simpa [part] using hx) (part_fits hk hy _ _)⟩
  obtain ⟨h1,h2,h3⟩ := hk
  exact pack_good (Finset.empty_subset _) h1 (by simp [h2]) (by rw [Finset.card_empty]; omega)

theorem reuse {D : Decoder X} {E : Decoder Y} {f : X → Bool} {g : Y → Bool}
    {u v : Bool} (hk : 0 < k) (hf : Codes D f k) (hg : Codes E g k)
    (hr : (∃ c, ∀ x, f x = c) ∧ (∃ c, ∀ y, g y = c) ∨
      (∀ x, f x = u) ∨ (∀ y, g y = v)) :
    Codes (join u v D E) (Sum.elim f g) k := by
  intro S hs
  obtain ⟨hs1,hs2⟩ := (split_fits _ _ _).mp hs
  obtain ⟨K,hl,hx⟩ := hf _ hs1
  obtain ⟨L,hr',hy⟩ := hg _ hs2
  by_cases el : (left S).Nonempty
  · by_cases er : (right S).Nonempty
    · have flatL (c) (h : ∀ x, f x = c) : Fits (fun _ => c) (left S) :=
        fun x b hb => (h x).symm.trans (hs1 x b hb)
      have flatR (c) (h : ∀ x, g x = c) : Fits (fun _ => c) (right S) :=
        fun x b hb => (h x).symm.trans (hs2 x b hb)
      rcases hr with ⟨⟨c,hc⟩,⟨e,he⟩⟩ | hu | hv
      · exact two_constants _ _ _ _ hk ⟨c,flatL c hc⟩ ⟨e,flatR e he⟩ el er
      · by_cases h : 2 ≤ L.card
        · exact reuse_right D u v hr' hy (flatL u hu) (Or.inr h)
        have := hr'.2.2
        exact two_constants _ _ _ _ hk ⟨u,flatL u hu⟩ (flat_small (by omega)) el er
      by_cases h : 2 ≤ K.card
      · exact reuse_left E u v hl hx (flatR v hv) (Or.inr h)
      have := hl.2.2
      exact two_constants _ _ _ _ hk (flat_small (by omega)) ⟨v,flatR v hv⟩ el er
    have he := Finset.not_nonempty_iff_eq_empty.mp er
    exact reuse_left E u v hl hx (by simp [he,Fits]) (Or.inl (by simp [he]))
  have he := Finset.not_nonempty_iff_eq_empty.mp el
  exact reuse_right D u v hr' hy (by simp [he,Fits]) (Or.inl (by simp [he]))

#print axioms parallel
#print axioms reuse

/-- A layout fixes the coordinate hierarchy and the defaults but not
the locations of paid branches. Both may vary between different tasks. -/
inductive Layout : Type → Type 1
  | tip : Layout Unit
  | node {X Y : Type} (u v : Bool) (A : Layout X) (B : Layout Y) : Layout (X ⊕ Y)

def Uniform (f : X → Bool) : Prop := ∃ c, ∀ x, f x = c

def Free (u v : Bool) (f : X → Bool) (g : Y → Bool) : Prop :=
  Uniform f ∧ Uniform g ∨ (∀ x, f x = u) ∨ (∀ y, g y = v)

noncomputable def cost : {X : Type} → Layout X → (X → Bool) → ℕ
  | _, .tip, _ => 1
  | _, .node u v A B, h =>
      let f := h ∘ Sum.inl
      let g := h ∘ Sum.inr
      if Free u v f g then max (cost A f) (cost B g) else cost A f + cost B g

noncomputable def decode : {X : Type} → Layout X → Decoder X
  | _, .tip => fun S _ => readBit S
  | _, .node u v A B => join u v (decode A) (decode B)

lemma positive (T : Layout X) (f : X → Bool) : 0 < cost T f := by
  induction T with
  | tip => simp [cost]
  | node u v A B ha hb =>
    simp only [cost]
    have h := ha (f ∘ Sum.inl)
    split <;> omega

lemma uniform_cost (T : Layout X) {f : X → Bool} (hf : Uniform f) :
    cost T f = 1 := by
  induction T with
  | tip => rfl
  | node u v A B ha hb =>
    obtain ⟨c,hc⟩ := hf
    have h1 : Uniform (f ∘ Sum.inl) := ⟨c,fun x => hc _⟩
    have h2 : Uniform (f ∘ Sum.inr) := ⟨c,fun x => hc _⟩
    have h : Free u v (f ∘ Sum.inl) (f ∘ Sum.inr) := Or.inl ⟨h1,h2⟩
    simp only [cost,ite_eq_left h,ha h1,hb h2,max_self]

lemma Codes.mono {D : Decoder X} {f : X → Bool} (hc : Codes D f k) (h : k ≤ l) :
    Codes D f l := by
  intro S hs
  obtain ⟨K,⟨h1,h2,h3⟩,hf⟩ := hc S hs
  exact ⟨K,⟨h1,by omega,h3⟩,hf⟩

theorem layout_codes (T : Layout X) (f : X → Bool) :
    Codes (decode T) f (cost T f) := by
  induction T with
  | tip =>
    intro S hs
    by_cases he : S.Nonempty
    · obtain ⟨⟨x,c⟩,hx⟩ := he
      have eq : S = {(x,c)} := by
        apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hx)
        rintro ⟨y,b⟩ hy
        have hxy : y = x := Subsingleton.elim _ _
        subst y
        exact Finset.mem_singleton.mpr (Prod.ext rfl ((hs x b hy).symm.trans (hs x c hx)))
      refine ⟨S,⟨Finset.Subset.rfl,by simp [eq,cost],min_le_right _ _⟩,?_⟩
      rw [eq]
      intro y b hy
      simp only [decode,bit_singleton]
      exact (Prod.mk.inj (Finset.mem_singleton.mp hy)).2.symm
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅,by simp [Good],by simp [Fits]⟩
  | node u v A B ha hb =>
    have eq : f = Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) := by
      funext x
      cases x <;> rfl
    have h1 := ha (f ∘ Sum.inl)
    have h2 := hb (f ∘ Sum.inr)
    simp only [decode,cost]
    split
    · rename_i h
      have hp := positive A (f ∘ Sum.inl)
      exact eq.symm ▸ reuse (hp.trans_le (le_max_left _ _))
        (h1.mono (le_max_left _ _)) (h2.mono (le_max_right _ _)) h
    exact eq.symm ▸ parallel h1 h2 u v

theorem layout_compress {H : Set (X → Bool)} (T : Layout X)
    (h : ∀ f ∈ H, cost T f ≤ k) : Compressible H (2*k) := by
  have pick (S) (hs : Realizable H S) :
      ∃ K : Sample X, K ⊆ S ∧ K.card ≤ 2*k ∧ Fits (decode T K) S := by
    obtain ⟨f,hf,hfit⟩ := hs
    obtain ⟨K,hk,hd⟩ := ((layout_codes T f).mono (h _ hf)) S hfit
    exact ⟨K,hk.1,hk.2.1,hd⟩
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else ∅,
    decode T,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

#print axioms layout_codes
#print axioms layout_compress

/-- Certificates may use different subclasses at each target row.
A free step needs only the two projected witnesses. A paid step needs
the witnesses to be realizable independently. -/
def Supported : {X : Type} → Layout X → Set (X → Bool) → (X → Bool) → Prop
  | _, .tip, H, _ => ∀ b, (fun _ => b) ∈ H
  | _, .node u v A B, H, f =>
      ∃ L R, Supported A L (f ∘ Sum.inl) ∧ Supported B R (f ∘ Sum.inr) ∧
        if Free u v (f ∘ Sum.inl) (f ∘ Sum.inr) then
          (∀ g ∈ L, ∃ h ∈ H, ∀ x, h (Sum.inl x) = g x) ∧
          (∀ g ∈ R, ∃ h ∈ H, ∀ y, h (Sum.inr y) = g y)
        else ∀ g ∈ L, ∀ h ∈ R, Sum.elim g h ∈ H

theorem supported_shatters (T : Layout X) (H : Set (X → Bool)) (f : X → Bool)
    (hs : Supported T H f) : ∃ U, Shatters H U ∧ U.card = cost T f := by
  induction T with
  | tip =>
    rw [Supported] at hs
    exact ⟨{()},fun b => ⟨_,hs (b ()),fun x _ => congrArg b (Subsingleton.elim _ _)⟩,
      by simp [cost]⟩
  | @node X Y u v A B ha hb =>
    rw [Supported] at hs
    obtain ⟨L,R,hl,hr,h⟩ := hs
    obtain ⟨U,hu,cu⟩ := ha L _ hl
    obtain ⟨V,hv,cv⟩ := hb R _ hr
    simp only [cost]
    split at h <;> rename_i he
    · rw [ite_eq_left he,← cu,← cv]
      by_cases hsize : V.card ≤ U.card
      · refine ⟨U.disjSum (∅ : Finset Y),?_,by simp [max_eq_left hsize]⟩
        intro b
        obtain ⟨g,hg,hfit⟩ := hu (b ∘ Sum.inl)
        obtain ⟨w,hw,hw'⟩ := h.1 g hg
        refine ⟨w,hw,?_⟩
        rintro (x|y) hx
        · exact (hw' _).trans (hfit _ (by simpa using hx))
        simp at hx
      refine ⟨(∅ : Finset X).disjSum V,?_,by simp [max_eq_right (le_of_not_ge hsize)]⟩
      intro b
      obtain ⟨g,hg,hfit⟩ := hv (b ∘ Sum.inr)
      obtain ⟨w,hw,hw'⟩ := h.2 g hg
      refine ⟨w,hw,?_⟩
      rintro (x|y) hx
      · simp at hx
      exact (hw' _).trans (hfit _ (by simpa using hx))
    refine ⟨U.disjSum V,?_,by rw [ite_eq_right he,Finset.card_disjSum,cu,cv]⟩
    intro b
    obtain ⟨g,hg,hg'⟩ := hu (b ∘ Sum.inl)
    obtain ⟨w,hw,hw'⟩ := hv (b ∘ Sum.inr)
    refine ⟨_,h g hg w hw,?_⟩
    rintro (x|y) hx
    · exact hg' x (by simpa using hx)
    exact hw' y (by simpa using hx)

theorem supported_compress (T : Layout X) {H : Set (X → Bool)} {d : ℕ}
    (hd : VCAtMost H d) (h : ∀ f ∈ H, Supported T H f) : Compressible H (2*d) := by
  apply layout_compress T
  intro f hf
  obtain ⟨U,hu,eq⟩ := supported_shatters T H f (h f hf)
  exact eq.symm.le.trans (hd U hu)

#print axioms supported_shatters
#print axioms supported_compress

end SampleCompression.SeedResearch.PathReuse
