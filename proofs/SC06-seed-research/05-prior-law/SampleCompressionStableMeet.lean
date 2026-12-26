import SampleCompressionMeetCover
import SampleCompressionAdaptiveFiber

/-! Recoverable keys give additive compression under conjunction. -/
namespace SampleCompression.SeedResearch
open scoped Classical
universe u
variable {X : Type u}

/-- Fixed priority recovers the selected key from any intermediate set
if no new eligible keys appear there. -/
theorem stable_choice (V : Sample X → Sample X → Prop)
    (h : ∀ S K U, V S K → K ⊆ U → U ⊆ S →
      V U K ∧ ∀ L, V U L → V S L) :
    ∃ key : Sample X → Sample X, ∀ S, (∃ K, V S K) →
      V S (key S) ∧ ∀ U, key S ⊆ U → U ⊆ S → key U = key S := by
  have wf : WellFounded (@WellOrderingRel (Sample X)) := WellOrderingRel.isWellOrder.wf
  have pick (S : Sample X) : ∃ K, (∃ L, V S L) →
      V S K ∧ ∀ L, V S L → ¬ WellOrderingRel L K := by
    by_cases hv : ∃ L, V S L
    · obtain ⟨K,hk,hmin⟩ := wf.has_min {K | V S K} hv
      exact ⟨K,fun _ => ⟨hk,hmin⟩⟩
    exact ⟨∅,fun hh => (hv hh).elim⟩
  choose key hk using pick
  refine ⟨key,?_⟩
  intro S hv
  obtain ⟨hs,hmin⟩ := hk S hv
  refine ⟨hs,?_⟩
  intro U hku hus
  obtain ⟨hu,hl⟩ := h S _ U hs hku hus
  obtain ⟨hu',hmin'⟩ := hk U ⟨_,hu⟩
  exact ((trichotomous_of WellOrderingRel (key U) (key S)).resolve_left
    (hmin _ (hl _ hu'))).resolve_right (hmin' _ hu)

/-- Once K is fixed, the residual class may depend on it. -/
theorem stable_residual_compress {H : Set (X → Bool)} {r m : ℕ}
    (key : Sample X → Sample X) (G : Sample X → Set (X → Bool))
    (h : ∀ S, Realizable H S → key S ⊆ S ∧ (key S).card ≤ r ∧
      (∀ U, key S ⊆ U → U ⊆ S → key U = key S) ∧ Realizable (G (key S)) (S \ key S))
    (hc : ∀ K, Compressible (G K) m) : Compressible H (r+m) := by
  choose enc dec hok using hc
  let out (U : Sample X) := writeKey (dec (key U) (U \ key U)) (key U)
  refine ⟨fun S => key S ∪ enc (key S) (S \ key S),out,?_⟩
  intro S hs
  obtain ⟨hk,hc',hst,hr⟩ := h S hs
  obtain ⟨ht,htc,hf⟩ := hok _ _ hr
  let T := enc (key S) (S \ key S)
  have sub : key S ∪ T ⊆ S := Finset.union_subset hk (ht.trans Finset.sdiff_subset)
  have eq : (key S ∪ T) \ key S = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_union.mp hu).resolve_left hn
    exact fun hz => Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right _ hz,(Finset.mem_sdiff.mp (ht hz)).2⟩
  refine ⟨sub,(Finset.card_union_le _ _).trans (Nat.add_le_add hc' htc),?_⟩
  change Fits (out (key S ∪ T)) S
  unfold out
  rw [hst _ Finset.subset_union_left sub,eq]
  exact override_fits hs hk hf

def positiveOn (g : X → Bool) (S : Sample X) : Prop :=
  ∀ x, (x,true) ∈ S → g x = true

def PositiveKey (A : Set (X → Bool)) (r : ℕ) (S K : Sample X) : Prop :=
  K ⊆ S ∧ K.card ≤ r ∧ (∀ p ∈ K, p.2 = true) ∧
    ∀ g ∈ A, positiveOn g K → positiveOn g S

theorem positive_stable (A : Set (X → Bool)) (r : ℕ) :
    ∃ key : Sample X → Sample X, ∀ S, (∃ K, PositiveKey A r S K) →
      PositiveKey A r S (key S) ∧ ∀ U, key S ⊆ U → U ⊆ S → key U = key S := by
  apply stable_choice
  rintro S K U ⟨_,hc,hpos,hg⟩ hk hu
  refine ⟨⟨hk,hc,hpos,fun g ha hp x hx => hg g ha hp x (hu hx)⟩,?_⟩
  rintro L ⟨hl,hlc,hlp,hg'⟩
  exact ⟨hl.trans hu,hlc,hlp,fun g ha hp => hg g ha (fun x hx => hg' g ha hp x (hk hx))⟩

theorem positive_exists {A : Set (X → Bool)} {r : ℕ} (hm : MeetClosed A)
    (hd : VCAtMost A r) {S : Sample X} {a : X → Bool} (ha : a ∈ A)
    (hp : positiveOn a S) : ∃ K, PositiveKey A r S K := by
  let P := (S.filter (fun p => p.2 = true)).image Prod.fst
  have pos (x) : x ∈ P ↔ (x,true) ∈ S := by
    constructor
    · intro hx
      obtain ⟨⟨z,b⟩,hz,he⟩ := Finset.mem_image.mp hx
      obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hz
      rwa [← show (z,b) = (x,true) from Prod.ext he hb]
    exact fun hx => Finset.mem_image.mpr ⟨(x,true),Finset.mem_filter.mpr ⟨hx,rfl⟩,rfl⟩
  obtain ⟨L,hg,hsh⟩ := generated_by_shattered hm
    ⟨a,ha,show ContainsAll a P from fun x hx => hp x ((pos x).mp hx)⟩
  refine ⟨L.image (fun x => (x,true)),?_,Finset.card_image_le.trans (hd L hsh),?_,?_⟩
  · intro p h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (pos x).mp (hg.1 hx)
  · intro p h
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  intro g ha' hp' x hx
  exact hg.2 g ha' (fun z hz => hp' z (Finset.mem_image.mpr ⟨_,hz,rfl⟩)) x ((pos x).mpr hx)

def AndClass (A B : Set (X → Bool)) : Set (X → Bool) :=
  {f | ∃ a ∈ A, ∃ b ∈ B, f = fun x => a x && b x}

/-- On the intersection of all A-sets covering K, only the second factor
is unknown. Outside, every observed label is negative. -/
noncomputable def forcedAt (A : Set (X → Bool)) (K : Sample X) (x : X) : Bool :=
  decide (∀ a ∈ A, positiveOn a K → a x = true)

def masked (p : X → Bool) (B : Set (X → Bool)) : Set (X → Bool) :=
  {f | ∃ b ∈ B, f = fun x => p x && b x}

lemma mask_compress {B : Set (X → Bool)} {m : ℕ} (hc : Compressible B m)
    (p : X → Bool) : Compressible (masked p B) m := by
  obtain ⟨enc,dec,hok⟩ := hc
  refine ⟨fun S => enc (S.filter (fun z => p z.1 = true)),fun U x => p x && dec U x,?_⟩
  rintro S ⟨_,⟨b,hb,rfl⟩,hf⟩
  have hr : Realizable B (S.filter (fun z => p z.1 = true)) := by
    refine ⟨b,hb,?_⟩
    intro x y hy
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hy
    change p x = true at hx
    simpa [hx] using hf x y hs
  obtain ⟨hu,hc',hd⟩ := hok _ hr
  refine ⟨hu.trans (Finset.filter_subset _ _),hc',?_⟩
  intro x y hy
  cases he : p x
  · simpa [he] using hf x y hy
  · simp only [he,Bool.true_and]
    exact hd x y (Finset.mem_filter.mpr ⟨hy,he⟩)

/-- Only positive generators for the first class and compression of the
second factor inside each forced region are needed. -/
theorem and_local {A B : Set (X → Bool)} {r m : ℕ}
    (hgen : ∀ S, Realizable (AndClass A B) S → ∃ K, PositiveKey A r S K)
    (hc : ∀ K, Compressible (masked (forcedAt A K) B) m) :
    Compressible (AndClass A B) (r+m) := by
  obtain ⟨key,hkey⟩ := positive_stable A r
  refine stable_residual_compress key _ ?_ hc
  intro S hs
  obtain ⟨⟨hk,hkc,_,hg⟩,hstable⟩ := hkey S (hgen S hs)
  obtain ⟨_,⟨a,ha,b,hb,rfl⟩,hf⟩ := hs
  refine ⟨hk,hkc,hstable,_,⟨b,hb,rfl⟩,?_⟩
  intro x y hy
  have hx := (Finset.mem_sdiff.mp hy).1
  have e : (a x && b x) = y := hf x y hx
  change (forcedAt A (key S) x && b x) = y
  cases y with
  | true =>
    have forced : forcedAt A (key S) x = true :=
      decide_eq_true (fun g hga hgp => hg g hga hgp x hx)
    simp [forced,(Bool.and_eq_true _ _).mp e]
  | false =>
    cases he : forcedAt A (key S) x
    · rfl
    have hp : positiveOn a (key S) := by
      intro z hz
      exact ((Bool.and_eq_true _ _).mp (hf z true (hk hz))).1
    have hax := of_decide_eq_true he a ha hp
    rw [hax] at e
    exact e

theorem and_compress {A B : Set (X → Bool)} {d m : ℕ} (hm : MeetClosed A)
    (hd : VCAtMost A d) (hc : Compressible B m) :
    Compressible (AndClass A B) (d+m) := by
  apply and_local (fun S hs => ?_) (fun K => mask_compress hc _)
  obtain ⟨_,⟨a,ha,b,_,rfl⟩,hf⟩ := hs
  exact positive_exists hm hd ha (fun x hx => ((Bool.and_eq_true _ _).mp (hf x true hx)).1)

#print axioms stable_residual_compress
#print axioms and_local
#print axioms and_compress

/-- First eligible key in a fixed order, with a separate default when
none is present. Eligibility is a predicate of the retained set alone. -/
theorem trigger_compress {H : Set (X → Bool)} {r m : ℕ}
    (E : Sample X → Prop) (G : Sample X → Set (X → Bool))
    (size : ∀ K, E K → K.card ≤ r)
    (hit : ∀ S, Realizable H S → ∀ K ⊆ S, E K → Realizable (G K) (S \ K))
    (miss : ∀ S, Realizable H S → (∀ K ⊆ S, ¬ E K) → Realizable (G ∅) S)
    (hc : ∀ K, Compressible (G K) m) : Compressible H (r+m) := by
  let V (S K : Sample X) := (K ⊆ S ∧ E K) ∨ (K = ∅ ∧ ∀ L ⊆ S, ¬ E L)
  have hV (S K U) (hv : V S K) (hk : K ⊆ U) (hu : U ⊆ S) :
      V U K ∧ ∀ L, V U L → V S L := by
    rcases hv with ⟨_,he⟩ | ⟨rfl,hn⟩
    · refine ⟨Or.inl ⟨hk,he⟩,?_⟩
      rintro L (⟨hl,he'⟩ | ⟨_,hn⟩)
      · exact Or.inl ⟨hl.trans hu,he'⟩
      exact (hn _ hk he).elim
    refine ⟨Or.inr ⟨rfl,fun L hl => hn _ (hl.trans hu)⟩,?_⟩
    rintro L (⟨hl,he⟩ | ⟨rfl,_⟩)
    · exact Or.inl ⟨hl.trans hu,he⟩
    exact Or.inr ⟨rfl,hn⟩
  obtain ⟨key,hkey⟩ := stable_choice V hV
  refine stable_residual_compress key G ?_ hc
  intro S hs
  have vok : ∃ K, V S K := by
    by_cases hh : ∃ K ⊆ S, E K
    · obtain ⟨K,hk,he⟩ := hh
      exact ⟨K,Or.inl ⟨hk,he⟩⟩
    exact ⟨∅,Or.inr ⟨rfl,fun K hk he => hh ⟨K,hk,he⟩⟩⟩
  obtain ⟨hv,hs'⟩ := hkey S vok
  rcases hv with ⟨hk,he⟩ | ⟨he,hn⟩
  · exact ⟨hk,size _ he,hs',hit _ hs _ hk he⟩
  exact ⟨by simp [he],by simp [he],hs',by simpa [he] using miss S hs hn⟩

/-- A canonical disagreeing point removes all pivot identification cost. -/
theorem pivot_additive {H : Set (X → Bool)} {m : ℕ} (base : X → Bool)
    (hc : ∀ x, Compressible (DisagreementFiber H base x) m) :
    Compressible H (1+m) := by
  let E (K : Sample X) := ∃ x b, K = {(x,b)} ∧ b ≠ base x
  let G (K : Sample X) := if h : K.Nonempty then
    DisagreementFiber H base (Classical.choose h).1 else {base}
  apply trigger_compress E G
  · rintro K ⟨x,b,rfl,_⟩
    simp
  · rintro S ⟨f,hf,hfit⟩ K hk ⟨x,b,rfl,hb⟩
    have hn : ({(x,b)} : Sample X).Nonempty := Finset.singleton_nonempty _
    have he : Classical.choose hn = (x,b) := Finset.mem_singleton.mp (Classical.choose_spec hn)
    simp only [G,dite_eq_left hn,he]
    refine ⟨f,⟨hf,?_⟩,fun y c hy => hfit y c (Finset.mem_sdiff.mp hy).1⟩
    rw [hfit x b (hk (Finset.mem_singleton_self _))]
    exact hb
  · intro S _ hn
    refine ⟨base,by simp [G],?_⟩
    intro x b hx
    exact (show b = base x from by
      by_contra h
      exact hn _ (Finset.singleton_subset_iff.mpr hx) ⟨x,b,rfl,h⟩).symm
  intro K
  unfold G
  split
  · exact hc _
  refine ⟨fun _ => ∅,fun _ => base,?_⟩
  rintro S ⟨f,hf,hfit⟩
  have he : f = base := hf
  subst f
  exact ⟨Finset.empty_subset _,by simp,hfit⟩

#print axioms trigger_compress
#print axioms pivot_additive

/-- The auxiliary family A specifies a closure operator. It need not
contain H. Restrict the target to the forced region outside K. -/
noncomputable def localCore (H A : Set (X → Bool)) (K : Sample X) : Set (X → Bool) :=
  masked (fun x => forcedAt A K x && decide ((x,true) ∉ K))
    {f | f ∈ H ∧ positiveOn f K}

theorem compress_local_core {H A : Set (X → Bool)} {r m : ℕ}
    (hgen : ∀ S, Realizable H S → ∃ K, PositiveKey A r S K)
    (hc : ∀ K, (∃ S, Realizable H S ∧ PositiveKey A r S K) →
      Compressible (localCore H A K) m) : Compressible H (r+m) := by
  obtain ⟨key,hkey⟩ := positive_stable A r
  let valid (K : Sample X) := ∃ S, Realizable H S ∧ PositiveKey A r S K
  let G (K : Sample X) := if valid K then localCore H A K else ∅
  apply stable_residual_compress key G
  · intro S hs
    obtain ⟨hk,hstable⟩ := hkey S (hgen S hs)
    have hv : valid (key S) := ⟨S,hs,hk⟩
    refine ⟨hk.1,hk.2.1,hstable,?_⟩
    simp only [G,ite_eq_left hv]
    obtain ⟨f,hf,hfit⟩ := hs
    refine ⟨_,⟨f,⟨hf,fun x hx => hfit x true (hk.1 hx)⟩,rfl⟩,?_⟩
    intro x y hy
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hy
    cases y with
    | false => simp [hfit x false hx]
    | true =>
      have he : forcedAt A (key S) x = true :=
        decide_eq_true (fun g hg hp => hk.2.2.2 g hg hp x hx)
      simp [hfit x true hx,he,hn]
  intro K
  unfold G
  split
  · exact hc _ (by assumption)
  refine ⟨fun _ => ∅,fun _ _ => false,?_⟩
  rintro S ⟨f,hf,_⟩
  contradiction

/-- The closure can only remove shattered sets from the positive slice. -/
theorem core_shatters {H A : Set (X → Bool)} {K : Sample X} {U : Finset X}
    (h : Shatters (localCore H A K) U) :
    (∀ x ∈ U, forcedAt A K x = true ∧ (x,true) ∉ K) ∧
      Shatters {f | f ∈ H ∧ positiveOn f K} U := by
  obtain ⟨_,⟨f,_,rfl⟩,hf⟩ := h (fun _ => true)
  have mask (x) (hx : x ∈ U) : forcedAt A K x = true ∧ (x,true) ∉ K := by
    have he := hf x hx
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    exact he.1
  refine ⟨mask,?_⟩
  intro b
  obtain ⟨_,⟨g,hg,rfl⟩,hfit⟩ := h b
  refine ⟨g,hg,?_⟩
  intro x hx
  simpa [(mask x hx).1,(mask x hx).2] using hfit x hx

#print axioms compress_local_core
#print axioms core_shatters

end SampleCompression.SeedResearch
