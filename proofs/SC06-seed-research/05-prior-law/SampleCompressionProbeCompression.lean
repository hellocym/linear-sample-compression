import SampleCompressionProbeAlphabet
import SampleCompressionFiniteTransport

/-! Linear compression for Boolean combinations with arbitrarily many
overlapping local factors, under an independent-probe hypothesis. -/
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
open SampleCompression.SideInformation
variable {I X : Type} {q r d : ℕ} {H : Set (X → Bool)}
variable {E : X → Finset I} {g : (I → Fin q) → X → Bool}
variable {G : I → Set (X → Bool)} {D : I → Sample X → X → Bool}

noncomputable def slots (E : X → Finset I) (K : Finset X) (i : I) : Sample X :=
  (K.filter (fun x => i ∈ E x)).product Finset.univ

noncomputable def keys (E : X → Finset I) (r : ℕ) (K : Finset X) (i : I) :=
  (slots E K i).powerset.filter (fun T => T.card ≤ r)

lemma key_spec {K : Finset X} {i : I} {T : Sample X} :
    T ∈ keys E r K i ↔ T ⊆ slots E K i ∧ T.card ≤ r := by simp [keys]

/-- If the factor itself has a smaller list than its local decoded
keys, the decoder can just use that list. -/
noncomputable def trim (F : Set (X → Bool)) (L : Finset (X → Bool)) : Finset (X → Bool) :=
  if hf : ∃ B : Finset (X → Bool), (∀ f, f ∈ F ↔ f ∈ B) ∧ B.card ≤ L.card then
    Classical.choose hf else L

lemma trim_le (F : Set (X → Bool)) (L : Finset (X → Bool)) : (trim F L).card ≤ L.card := by
  unfold trim
  split
  · rename_i h
    exact (Classical.choose_spec h).2
  exact le_rfl

lemma trim_size {F : Set (X → Bool)} {B : Finset (X → Bool)} (h : ∀ f ∈ F, f ∈ B)
    (L : Finset (X → Bool)) : (trim F L).card ≤ B.card := by
  by_cases le : L.card ≤ B.card
  · exact (trim_le F L).trans le
  -- The global option uses the intrinsic finite set, so its size
  -- does not depend on a particular enumeration of the factor.
  have hs : ∃ A : Finset (X → Bool), (∀ f, f ∈ F ↔ f ∈ A) ∧ A.card ≤ L.card := by
    refine ⟨B.filter (fun f => f ∈ F),?_,(Finset.card_filter_le _ _).trans (le_of_not_ge le)⟩
    intro f
    exact ⟨fun hf => Finset.mem_filter.mpr ⟨h f hf,hf⟩,fun hf => (Finset.mem_filter.mp hf).2⟩
  rw [trim,dite_eq_left hs]
  exact Finset.card_le_card (fun f hf => h f (((Classical.choose_spec hs).1 f).mpr hf))

lemma trim_use {F : Set (X → Bool)} {L : Finset (X → Bool)}
    {f u : X → Bool} (hf : f ∈ F) (hu : u ∈ L) :
    f ∈ trim F L ∨ u ∈ trim F L := by
  unfold trim
  split
  · rename_i h
    exact Or.inl (((Classical.choose_spec h).1 f).mp hf)
  exact Or.inr hu

noncomputable def choices (G : I → Set (X → Bool)) (D : I → Sample X → X → Bool)
    (E : X → Finset I) (r : ℕ) (K : Finset X) (i : I) :=
  trim (G i) ((keys E r K i).image (D i))

def Small (G : I → Set (X → Bool)) (q r : ℕ) : Prop :=
  ∀ i, ∃ B : Finset (X → Bool), (∀ f ∈ G i, f ∈ B) ∧ B.card ≤ (q+2)^r

lemma choices_le (K : Finset X) (i : I) :
    (choices G D E r K i).card ≤ (keys E r K i).card :=
  (trim_le _ _).trans Finset.card_image_le

lemma choices_affordable (K : Finset X) :
    Affordable E K r (fun i => (choices G D E r K i).card) := by
  intro i m hm
  exact small_rate (fun _ h => key_spec.mp h)
    (by simp [slots,degree,Finset.card_product]) (choices_le K i) hm

lemma choices_capped (K : Finset X) (hq : 2 ≤ q) (hs : Small G q r) :
    Capped q r (fun i => (choices G D E r K i).card) := by
  intro i
  obtain ⟨B,hB,hc⟩ := hs i
  apply Nat.clog_le_of_le_pow
  apply (trim_size hB _).trans
  apply hc.trans
  have h : q+2 ≤ 2^(2*width q) := by
    rw [mul_comm,pow_mul]
    exact (show q+2 ≤ q^2 by nlinarith).trans (Nat.pow_le_pow_left (width_le q) 2)
  apply (Nat.pow_le_pow_left h r).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by rw [add_mul,one_mul]; omega)

variable [Fintype I]

lemma list_by_bits {b : ℕ} {K : Finset X}
    (bound : ∑ i ∈ K.biUnion E, Nat.clog 2 (choices G D E r K i).card ≤ b) :
    (Fintype.piFinset (choices G D E r K)).card ≤ 2^b := by
  let a (i) := (choices G D E r K i).card
  let U := K.biUnion E
  have he : ∑ i, Nat.clog 2 (a i) = ∑ i ∈ U, Nat.clog 2 (a i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ U)
    intro i _ hi
    have empty : K.filter (fun x => i ∈ E x) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact hi (Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mp hx⟩)
    have ha : a i ≤ 1 := by
      apply (choices_le K i).trans
      unfold keys
      apply (Finset.card_filter_le _ _).trans
      simp [slots,empty]
    exact Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow (by simpa using ha))
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ i, 2^(Nat.clog 2 (a i)) := Finset.prod_le_prod
      (fun i _ => Nat.le_pow_clog (by decide) (a i))
    _ = 2^(∑ i, Nat.clog 2 (a i)) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := by
      rw [he]
      apply Nat.pow_le_pow_right (by decide)
      exact bound

lemma list_count (hd : VCAtMost H d) (hr : Rich E g) (hq : 2 ≤ q)
    (hg : ∀ v, g v ∈ H) (hs : ∀ x, q < (E x).card → Small G q r)
    (K : Finset X) (hk : K.card ≤ r*d) (hp : 0 < r) :
    (Fintype.piFinset (choices G D E r K)).card ≤ 2^(36*(r*d)) := by
  let a (i) := (choices G D E r K i).card
  let U := K.biUnion E
  have hu : ∀ i ∈ U, ∃ x ∈ K, i ∈ E x := fun _ hi => Finset.mem_biUnion.mp hi
  have lim := budget hd hr hq hg a (choices_affordable K)
    (fun x _ hx => choices_capped K hq (hs x hx)) U hu
  apply list_by_bits
  apply lim.trans
  have h := Nat.mul_le_mul_right d hp
  nlinarith

#print axioms list_count

/-- A gate reads only the active factor labels at x. -/
noncomputable def combine (E : X → Finset I) (gate : X → (I → Bool) → Bool)
    (f : I → X → Bool) (x : X) : Bool :=
  gate x (fun i => if i ∈ E x then f i x else false)

def Model (E : X → Finset I) (gate : X → (I → Bool) → Bool)
    (G : I → Set (X → Bool)) : Set (X → Bool) :=
  {h | ∃ f, (∀ i, f i ∈ G i) ∧ h = combine E gate f}

variable {gate : X → (I → Bool) → Bool}

theorem select_by_count (boundU : ∀ V : Finset X, (V.biUnion E).card ≤ d)
    (localCode : ∀ i S, Realizable (G i) S →
      ∃ T ⊆ S, T.card ≤ r ∧ Fits (D i T) S)
    {S : Sample X} (hS : Realizable (Model E gate G) S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r*d ∧
      ∃ f ∈ Fintype.piFinset (choices G D E r (K.image Prod.fst)), Fits (combine E gate f) S := by
  obtain ⟨_,⟨f,hf,rfl⟩,fit⟩ := hS
  let V := S.image Prod.fst
  let U := V.biUnion E
  have bound : U.card ≤ d := boundU V
  let L (i : I) := (V.filter fun x => i ∈ E x).image (fun x => (x,f i x))
  have real (i : I) : Realizable (G i) (L i) := by
    refine ⟨f i,hf i,?_⟩
    intro x b hx
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
    have hh := Prod.mk.inj he
    exact (congrArg (f i) hh.1.symm).trans hh.2
  choose T sub hc ht using fun i => localCode i _ (real i)
  let draw (p : X × Bool) := (p.1,combine E gate f p.1)
  let K := U.biUnion fun i => (T i).image draw
  have loc (i) (p) (hp : p ∈ T i) : p.1 ∈ V ∧ i ∈ E p.1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub i hp)
    exact Finset.mem_filter.mp hx
  have hk (i) (p) (hp : p ∈ T i) : draw p ∈ K :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_biUnion.mpr ⟨p.1,loc i p hp⟩,
      Finset.mem_image_of_mem draw hp⟩
  have ks : K ⊆ S := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨x,b⟩,hx,he⟩ := Finset.mem_image.mp (loc i z hz).1
    change x = z.1 at he
    change (z.1,combine E gate f z.1) ∈ S
    rwa [← he,fit x b hx]
  have ck : K.card ≤ r*d := by
    rw [mul_comm]
    exact (Finset.card_biUnion_le_card_mul U (fun i => (T i).image draw) r
      (fun i _ => Finset.card_image_le.trans (hc i))).trans (Nat.mul_le_mul_right _ bound)
  have cand (i) : ∃ u ∈ choices G D E r (K.image Prod.fst) i, Fits u (L i) := by
    have avail : T i ∈ keys E r (K.image Prod.fst) i := by
      refine key_spec.mpr ⟨?_,hc i⟩
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨draw p,hk i p hp,rfl⟩,(loc i p hp).2⟩,Finset.mem_univ _⟩
    rcases trim_use (hf i) (Finset.mem_image_of_mem (D i) avail) with h|h
    · exact ⟨f i,h,by
        intro x b hx
        obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
        have hh := Prod.mk.inj he
        exact (congrArg (f i) hh.1.symm).trans hh.2⟩
    exact ⟨D i (T i),h,ht i⟩
  choose u hu hw using cand
  refine ⟨K,ks,ck,u,Fintype.mem_piFinset.mpr hu,?_⟩
  intro x b hx
  apply Eq.trans _ (fit x b hx)
  apply congrArg (gate x)
  funext i
  by_cases hi : i ∈ E x
  · simp only [ite_eq_left hi]
    exact hw i x _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(x,b),hx,rfl⟩,hi⟩,rfl⟩)
  simp only [ite_eq_right hi]

theorem select_keys (hd : VCAtMost H d) (hr : Rich E g) (hq : 2 ≤ q)
    (hg : ∀ v, g v ∈ H)
    (localCode : ∀ i S, Realizable (G i) S →
      ∃ T ⊆ S, T.card ≤ r ∧ Fits (D i T) S)
    {S : Sample X} (hS : Realizable (Model E gate G) S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r*d ∧
      ∃ f ∈ Fintype.piFinset (choices G D E r (K.image Prod.fst)), Fits (combine E gate f) S := by
  refine select_by_count (d := d) ?_ localCode hS
  intro V
  obtain ⟨W,hw,hc⟩ := all_coords hr hq (V.biUnion E) (fun i hi => by
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
    exact ⟨x,hx⟩)
  rw [← hc]
  exact hw.bound hg hd

#print axioms select_keys

theorem side_by_count {b : ℕ} (boundU : ∀ V : Finset X, (V.biUnion E).card ≤ d)
    (count : ∀ (D : I → Sample X → X → Bool) (K : Finset X), K.card ≤ r*d →
      (Fintype.piFinset (choices G D E r K)).card ≤ 2^b)
    (hl : ∀ i, Compressible (G i) r) (gate : X → (I → Bool) → Bool) :
    SideCompressible (Model E gate G) (r*d) b := by
  choose enc D good using hl
  let L (K : Sample X) := Fintype.piFinset (choices G D E r (K.image Prod.fst))
  let M := 2^b
  have size (K : Sample X) (hk : K.card ≤ r*d) : (L K).card ≤ M :=
    count D _ (Finset.card_image_le.trans hk)
  let rank (K : Sample X) (hk : K.card ≤ r*d) : ↥(L K) ↪ Fin M :=
    (Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact size K hk))
  let which (p : Sample X × Fin M) (f : ↥(L p.1)) :=
    ∃ hk : p.1.card ≤ r*d, rank p.1 hk f = p.2
  let out (p : Sample X × Fin M) :=
    if h : ∃ f, which p f then combine E gate (Classical.choose h).val else fun _ => false
  have pick (S) (hs : Realizable (Model E gate G) S) :
      ∃ p : Sample X × Fin M, p.1 ⊆ S ∧ p.1.card ≤ r*d ∧ Fits (out p) S := by
    obtain ⟨K,hk,hc,f,hf,hfit⟩ := select_by_count (D := D) boundU
      (fun i T ht => ⟨enc i T,good i T ht⟩) hs
    let u : ↥(L K) := ⟨f,hf⟩
    let p := (K,rank K hc u)
    have hit : ∃ w, which p w := ⟨u,hc,rfl⟩
    obtain ⟨hk',he⟩ := Classical.choose_spec hit
    have eq : Classical.choose hit = u := (rank K hc).injective he
    refine ⟨p,hk,hc,?_⟩
    unfold out
    rw [dite_eq_left hit,eq]
    exact hfit
  refine ⟨fun S => if h : Realizable (Model E gate G) S then Classical.choose (pick S h)
    else (∅,⟨0,by positivity⟩),out,?_⟩
  intro S h
  simpa only [dite_eq_left h] using Classical.choose_spec (pick S h)

theorem side (hd : VCAtMost H d) (hr : Rich E g) (hq : 2 ≤ q)
    (hg : ∀ v, g v ∈ H) (hs : ∀ x, q < (E x).card → Small G q r)
    (hp : 0 < r) (hl : ∀ i, Compressible (G i) r) (gate : X → (I → Bool) → Bool) :
    SideCompressible (Model E gate G) (r*d) (36*(r*d)) := by
  refine side_by_count (d := d) ?_ (fun _ K hk => list_count hd hr hq hg hs K hk hp) hl gate
  intro V
  obtain ⟨W,hw,hc⟩ := all_coords hr hq (V.biUnion E) (fun i hi => by
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
    exact ⟨x,hx⟩)
  rw [← hc]
  exact hw.bound hg hd

/-- Ordinary compression for the entire Boolean model, using any
VC-d reference class containing the independent probes. -/
theorem compress (hd : VCAtMost H d) (hr : Rich E g) (hq : 2 ≤ q)
    (hg : ∀ v, g v ∈ H) (hs : ∀ x, q < (E x).card → Small G q r)
    (hp : 0 < r) (hl : ∀ i, Compressible (G i) r) (gate : X → (I → Bool) → Bool) :
    Compressible (Model E gate G) (120*(r*d)) := by
  by_cases hn : 0 < d
  · have h := eliminate_all FiniteTransport.bit_elimination (side hd hr hq hg hs hp hl gate)
    exact compressible_mono h (by have := Nat.mul_pos hp hn; omega)
  have emp (x) : E x = ∅ := by
    apply Finset.card_eq_zero.mp
    obtain ⟨W,hw,hh⟩ := all_coords hr hq (E x) (fun i hi => ⟨x,hi⟩)
    have := hw.bound hg hd
    omega
  refine ⟨fun _ => ∅,fun _ x => gate x (fun _ => false),?_⟩
  rintro S ⟨_,⟨f,_,rfl⟩,h⟩
  exact ⟨Finset.empty_subset _,by simp,fun x b hb => by simpa [combine,emp] using h x b hb⟩

#print axioms side
#print axioms compress

end SampleCompression.SeedResearch.Probe
