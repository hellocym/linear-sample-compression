import SampleCompressionShatteredHall
import SampleCompressionGridLift
import SampleCompressionSeedCount

/-! Many different seed domains are needed even when each message is short. -/
namespace SampleCompression.SeedResearch.SeedCount
open scoped Classical
open ShatteredHall
universe u v
variable {X : Type u} {ι : Type v} {H R : Set (X → Bool)} {s d n m L : ℕ}

/-- A sample not containing any nonempty domain from D must use the
default branch. -/
def Unhit (D : Finset (Finset X)) (S : Sample X) : Prop :=
  ∀ A ∈ D, A.Nonempty → ¬ A ⊆ dom S

def Fallback (H : Set (X → Bool)) (m : ℕ) (D : Finset (Finset X)) : Prop :=
  ¬ TestTree (fun T => Realizable H T ∧ Unhit D T) (m+1) ∅

/-- The set of allowed nonempty domains restricts the original tree cover.
No bound on the size of an individual seed is needed for this obstruction. -/
def UsesDomains (H : Set (X → Bool)) (m : ℕ) (D : Finset (Finset X)) : Prop :=
  ∃ P : Sample X → Sample X → Prop, (∀ K, ¬ TestTree (P K) (m+1) ∅) ∧
    ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ (K.Nonempty → dom K ∈ D) ∧
      ∀ T ⊆ S \ K, T.card = m+1 → P K T

theorem uses_fallback {D : Finset (Finset X)} (h : UsesDomains H m D) : Fallback H m D := by
  obtain ⟨p,hp,hs⟩ := h
  intro ht
  apply hp ∅
  refine ht.transfer (m := m+1) (by simp) ?_
  rintro S hc ⟨hr,hn⟩
  obtain ⟨K,hk,hd,hq⟩ := hs S hr
  have he : K = ∅ := by
    by_contra hne
    have he := Finset.nonempty_iff_ne_empty.mpr hne
    exact hn _ (hd he) (he.image _) (Finset.image_mono _ hk)
  subst K
  exact hq _ (by simp) hc

theorem peel_fallback [Fintype ι] {T : ι → Sample X} {g : ι → X → Bool}
    (h : Peelable R T (2^m)) (hc : Covers H T g) :
    Fallback H m (Finset.univ.image fun i => dom (T i)) := by
  let E := Finset.univ.filter fun i => T i = ∅
  have he : E.card ≤ 2^m := by
    by_cases hh : E.Nonempty
    · obtain ⟨f,_,_,hb⟩ := h E hh
      have eq : E.filter (fun i => Fits f (T i)) = E := by
        apply Finset.filter_eq_self.mpr
        intro i hi
        simp [(Finset.mem_filter.mp hi).2,Fits]
      rwa [eq] at hb
    simp [Finset.not_nonempty_iff_eq_empty.mp hh]
  intro ht
  have htree : TestTree (fun U => ∃ i : ↥E, Fits (g i.val) U) (m+1) ∅ := by
    refine ht.transfer (m := m+1) (by simp) ?_
    rintro S _ ⟨hr,hn⟩
    obtain ⟨i,hi,hfit⟩ := hc _ hr
    have hi' : T i = ∅ := by
      by_contra hne
      exact hn _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        ((Finset.nonempty_iff_ne_empty.mpr hne).image _) hi
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩⟩,hfit⟩
  have hh := (tree_counts (fun i : ↥E => g i.val) htree).trans (Finset.card_le_univ _)
  rw [Fintype.card_coe] at hh
  exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self m)).not_ge (hh.trans he)

lemma dom_witness {U : Sample X} {x : X} (h : x ∈ dom U) :
    ∃ p ∈ U, p.1 = x := Finset.mem_image.mp h

/-- Every vertical line is a complete threshold problem. -/
theorem hit_line (hs : 0 < s) (hl : 2^(m+1) ≤ L)
    {D : Finset (Finset (Point s n L))} (h : Fallback (family s n L) m D)
    (t : Line s n) : ∃ A ∈ D, A.Nonempty ∧ ∀ x ∈ A, x.1 = t := by
  by_contra hn
  let i : Fin s := ⟨0,hs⟩
  let a (j : Fin (2^(m+1))) : Index s n L := (i,t i,⟨j.val,by omega⟩)
  apply h
  refine Grid.prefix_tree (fun x => x.1 = t) _ _ (fun j => row (a j))
    ?_ (by simp [Fits]) (by simp) ?_
  · intro k
    refine ⟨(t,Fin.castLE hl k),rfl,fun j => ?_⟩
    simp [row,a]
  intro j U hf hu
  refine ⟨⟨_,⟨a j,rfl⟩,hf⟩,?_⟩
  intro A ha he hsub
  apply hn
  refine ⟨A,ha,he,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := dom_witness (hsub hx)
  exact hu p hp

theorem domain_count (hs : 0 < s) (hl : 2^(m+1) ≤ L)
    {D : Finset (Finset (Point s n L))} (h : Fallback (family s n L) m D) :
    n^s ≤ D.card := by
  choose A ha he hp using hit_line hs hl h
  have hi : Function.Injective A := by
    intro t u htu
    obtain ⟨x,hx⟩ := he t
    exact (hp t x hx).symm.trans (hp u x (htu ▸ hx))
  have hh := Finset.card_le_card (show Finset.univ.image A ⊆ D from by
    intro B hb
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb
    exact ha t)
  rwa [Finset.card_image_of_injective _ hi,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh

#print axioms uses_fallback
#print axioms domain_count
#print axioms peel_fallback

/-- The number of records is at most the reference population times
the peeling allowance, even though outputs can be arbitrary. -/
theorem peel_population [Fintype ι] {T : ι → Sample X} {q : ℕ}
    (h : Peelable R T q) {C : Finset (X → Bool)} (hC : ∀ f ∈ R, f ∈ C) :
    Fintype.card ι ≤ C.card * q := by
  obtain ⟨J,_,hc,w,hw⟩ := peel_subfamily h Finset.univ
  choose g hg hf ho using fun j : ↥J => hw j.val j.property
  have hi : Function.Injective g := by
    intro i j he
    by_contra hn
    have hij : i.val ≠ j.val := fun e => hn (Subtype.ext e)
    have h1 := ho i _ j.property (by rw [he]; exact hf j) hij.symm
    have h2 := ho j _ i.property (by rw [← he]; exact hf i) hij
    exact h1.not_ge h2.le
  have hm : Finset.univ.image g ⊆ C := by
    intro f hmem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
    exact hC _ (hg i)
  have hh := Finset.card_le_card hm
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at hh
  rw [Finset.card_univ] at hc
  exact hc.trans (Nat.mul_le_mul_right _ hh)

lemma template_count [Fintype ι] (T : ι → Sample X) :
    (Finset.univ.image fun i => dom (T i)).card ≤ Fintype.card ι :=
  Finset.card_image_le.trans (Finset.card_univ.le)

theorem reference_lower [Fintype ι] (hs : 0 < s) (hl : 2^(m+1) ≤ L)
    {T : ι → Sample (Point s n L)} {g : ι → Point s n L → Bool}
    {R : Set (Point s n L → Bool)} {C : Finset (Point s n L → Bool)}
    (hC : ∀ f ∈ R, f ∈ C) (hp : Peelable R T (2^m)) (hc : Covers (family s n L) T g) :
    n^s ≤ C.card * 2^m := by
  have hh := domain_count hs hl (peel_fallback hp hc)
  exact hh.trans ((template_count T).trans (peel_population hp hC))

/-- A reference population consisting of the original hypotheses is too
small. This rules out the proposed peeling construction, not compression. -/
theorem no_self_peeling [Fintype ι] (hs : 0 < s) (hl : 2^(m+1) ≤ L)
    (hn : s * (n * (L+1)) * 2^m < n^s)
    (T : ι → Sample (Point s n L)) (g : ι → Point s n L → Bool)
    (hp : Peelable (family s n L) T (2^m)) : ¬ Covers (family s n L) T g := by
  intro hc
  apply hn.not_ge
  have hh := reference_lower hs hl (C := Finset.univ.image row)
    (by rintro _ ⟨a,rfl⟩; exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩) hp hc
  exact hh.trans (Nat.mul_le_mul_right _ (size s n L))

theorem power_gap {p : ℕ} (hp : p < s) (L C : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ C * (s * (n * (L+1)))^p < n^s := by
  let n := C*(s*(L+1))^p+2
  have hn : 0 < n := by unfold n; omega
  refine ⟨n,by unfold n; omega,?_⟩
  calc
    _ = (C*(s*(L+1))^p)*n^p := by
      rw [mul_comm n (L+1),← mul_assoc s (L+1) n,mul_pow,mul_assoc]
    _ < n * n^p := Nat.mul_lt_mul_of_pos_right (by unfold n; omega) (pow_pos hn p)
    _ = n^(p+1) := by rw [mul_comm,pow_succ]
    _ ≤ n^s := Nat.pow_le_pow_right hn hp

/-- For each fixed tree height m and VC bound d+1 the exponent of a
uniform polynomial vocabulary bound cannot be below 2^(d+1)-1. -/
theorem polynomial_obstruction {p : ℕ} (hp : p < 2^(d+1)-1) (m C : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧
      let s := 2^(d+1)-1
      let L := 2^(m+1)
      let H := family s n L
      VCAtMost H (d+1) ∧ (∃ A, Shatters H A ∧ A.card = d+1) ∧
      Compressible H (d+1) ∧
      ∀ D, UsesDomains H m D →
        C * (Finset.univ.image (row (s := s) (n := n) (L := L))).card^p < D.card := by
  obtain ⟨n,hn,hgap⟩ := power_gap hp (2^(m+1)) C
  have hs : 0 < 2^(d+1)-1 := by omega
  have hs' : 2^(d+1)-1 < 2^(d+1) := by omega
  refine ⟨n,hn,vc hs' _ _,exact_vc rfl hn (by positivity) (by omega),compress hs hs' _ _,?_⟩
  intro D hD
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (size _ _ _) p))
    (hgap.trans_le (domain_count hs le_rfl (uses_fallback hD)))

#print axioms distinguish
#print axioms reference_lower
#print axioms no_self_peeling
#print axioms polynomial_obstruction

/-- Applies to arbitrary decoders, including improper ones. The total
bit alphabet is shared, and D only has to include domains actually used. -/
theorem side_uses {D : Finset (Finset X)}
    (enc : Sample X → Sample X × Fin (2^m))
    (dec : Sample X × Fin (2^m) → X → Bool)
    (h : ∀ S, Realizable H S → (enc S).1 ⊆ S ∧
      ((enc S).1.Nonempty → dom (enc S).1 ∈ D) ∧ Fits (dec (enc S)) S) :
    UsesDomains H m D := by
  refine ⟨fun K U => ∃ j, Fits (dec (K,j)) U,?_,?_⟩
  · intro K ht
    have hc := (tree_counts (fun j => dec (K,j)) ht).trans (Finset.card_le_univ _)
    rw [Fintype.card_fin] at hc
    exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self m)).not_ge hc
  intro S hs
  obtain ⟨hk,hd,hfit⟩ := h _ hs
  exact ⟨_,hk,hd,fun U hu _ => ⟨(enc S).2,fun x b hx =>
    hfit x b (Finset.mem_sdiff.mp (hu hx)).1⟩⟩

/-- Saving one point for the last positive carries all geometric
information. The remaining index is one of the s prefix predictions. -/
theorem one_point_side {level : X → ℕ} {p : X → Fin s → X → Bool}
    (hp : PrefixList H level p) (hs : s ≤ 2^m) : SideInformation.SideCompressible H 1 m := by
  let dec (u : Sample X × Fin (2^m)) :=
    if hk : u.1.Nonempty then
      if hi : u.2.val < s then p (Classical.choose hk).1 ⟨u.2.val,hi⟩ else fun _ => false
    else fun _ => false
  have pick (S : Sample X) (hr : Realizable H S) :
      ∃ u : Sample X × Fin (2^m), u.1 ⊆ S ∧ u.1.card ≤ 1 ∧ Fits (dec u) S := by
    obtain ⟨key,hk⟩ := last_key level
    obtain ⟨ht,hsub,hc,_⟩ := hk S
    obtain ⟨g,hg,hfit⟩ := hr
    rcases ht with ⟨he,hn⟩ | ⟨z,he,hz,hm⟩
    · refine ⟨(∅,0),Finset.empty_subset _,by simp,?_⟩
      intro x b hx
      cases b
      · simp [dec]
      exact (hn _ hx).elim
    obtain ⟨i,hi⟩ := hp g hg z (hfit z true hz)
    have hh : (key S).Nonempty := ⟨_,by rw [he]; exact Finset.mem_singleton_self _⟩
    have hz' : Classical.choose hh = (z,true) :=
      Finset.mem_singleton.mp (he.subset (Classical.choose_spec hh))
    refine ⟨(key S,Fin.castLE hs i),hsub,hc,?_⟩
    intro x b hx
    simp only [dec,dite_eq_left hh,Fin.val_castLE,dite_eq_left i.isLt,hz',Fin.eta,hi,hfit _ _ hx]
    cases b
    · simp
    simp [hm x hx]
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else (∅,0),
    dec,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

theorem singleton_domains [Fintype X] (h : SideInformation.SideCompressible H 1 m) :
    UsesDomains H m (Finset.univ.image fun x : X => ({x} : Finset X)) := by
  obtain ⟨enc,dec,hc⟩ := h
  apply side_uses enc dec
  intro S hs
  obtain ⟨hk,hcard,hf⟩ := hc _ hs
  refine ⟨hk,?_,hf⟩
  intro hn
  have he := le_antisymm hcard (Finset.card_pos.mpr hn)
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp he
  exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,by simp [dom,hp]⟩

lemma singleton_count (X : Type u) [Fintype X] :
    (Finset.univ.image fun x : X => ({x} : Finset X)).card ≤ Fintype.card X :=
  Finset.card_image_le.trans Finset.card_univ.le

theorem upper (hs : s ≤ 2^m) (n L : ℕ) :
    SideInformation.SideCompressible (family s n L) 1 m ∧
    ∃ D, UsesDomains (family s n L) m D ∧ D.card ≤ n^s * L := by
  have hc := one_point_side (has_prefix s n L) hs
  refine ⟨hc,_,singleton_domains hc,(singleton_count _).trans ?_⟩
  simp [Point,Line,Fintype.card_prod]

#print axioms side_uses
#print axioms one_point_side
#print axioms upper

end SampleCompression.SeedResearch.SeedCount
