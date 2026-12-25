import SampleCompressionProperEnsemble
import SampleCompressionWeightedTraceTests

/-! A finite, integer-only strong law and a mass-concentration shortcut.
This isolates a sufficient target avoiding the full dual VC overhead:
a constant number of short-trained rows carrying half a strong law. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

def StrongLaw (C : Finset (X → Bool)) (S : Sample X) : Prop :=
  ∃ w : (X → Bool) → ℕ, 0 < ∑ g∈C,w g ∧
    ∀ p∈S, 7*(∑ g∈C,w g) ≤ 8*(∑ g∈C.filter (fun g => g p.1=p.2),w g)

/-- A 15/16 accurate row on each weighted multiset suffices to obtain a
7/8 pointwise integer law; no real minimax theorem is needed. -/
lemma strong_weight_budget {n c M W : ℕ} (hc : 15*n≤16*c)
    (hw : 2^c≤W) (hW : 8^n*W≤15^n*M) : 2^n≤M^64 := by
  have h1 : 2^(3*n+c)≤15^n*M := by
    rw [Nat.pow_add,Nat.pow_mul]
    exact (Nat.mul_le_mul_left _ hw).trans hW
  have h2 := Nat.pow_le_pow_left h1 16
  have h3 : 2^(63*n)≤(15^16)^n*M^16 := by
    calc
      _ ≤ 2^((3*n+c)*16) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(3*n+c))^16 := by rw [Nat.pow_mul]
      _ ≤ (15^n*M)^16 := h2
      _ = (15^16)^n*M^16 := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm n 16,Nat.pow_mul]
  have h4 := Nat.pow_le_pow_left h3 4
  have h5 : (2*(15^16)^4)^n≤((2^63)^4)^n :=
    Nat.pow_le_pow_left (by norm_num) _
  have h6 : 2^n*(15^16)^(n*4)≤(15^16)^(n*4)*M^64 := by
    calc
      2^n*(15^16)^(n*4) = (2*(15^16)^4)^n := by
        rw [Nat.mul_pow]
        congr 1
        calc
          (15^16)^(n*4) = (15^16)^(4*n) := by rw [Nat.mul_comm n 4]
          _ = ((15^16)^4)^n := Nat.pow_mul _ _ _
      _ ≤ ((2^63)^4)^n := h5
      _ = (2^(63*n))^4 := by
        rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
        congr 1
        omega
      _ ≤ ((15^16)^n*M^16)^4 := h4
      _ = (15^16)^(n*4)*M^64 := by
        rw [Nat.mul_pow,← Nat.pow_mul (15^16) n 4,← Nat.pow_mul M 16 4]
  rw [Nat.mul_comm (2^n)] at h6
  exact Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos (by decide))

theorem strongLaw_of_weighted_tests {C : Finset (X → Bool)} {S : Sample X}
    {t : ℕ} (hc : C.card≤2^t)
    (h : ∀ L : List (X × Bool), (∀ p∈L, p∈S) →
      ∃ g∈C, 15*L.length≤16*listCorrect g L) : StrongLaw C S := by
  classical
  obtain ⟨g,hg,_⟩ := h [] (by simp)
  have hC : C.Nonempty := ⟨g,hg⟩
  by_contra hn
  have step (L : List (X × Bool)) : ∃ p∈S, 8*listTotal C (p::L)≤15*listTotal C L := by
    have hbad : ∃ p∈S, 8*(∑ g∈C.filter (fun g => g p.1=p.2),listWeight g L)<7*listTotal C L := by
      by_contra hneg
      push Not at hneg
      exact hn ⟨fun g => listWeight g L,listTotal_pos hC L,hneg⟩
    obtain ⟨p,hp,hb⟩ := hbad
    refine ⟨p,hp,?_⟩
    rw [listTotal_cons]
    omega
  have build (n : ℕ) : ∃ L : List (X × Bool), L.length=n ∧
      (∀ p∈L, p∈S) ∧ 8^n*listTotal C L≤15^n*C.card := by
    induction n with
    | zero => exact ⟨[],rfl,by simp,by simp [listTotal,listWeight,listCorrect]⟩
    | succ n ih =>
      obtain ⟨L,hL,hLS,hW⟩ := ih
      obtain ⟨p,hp,hstep⟩ := step L
      refine ⟨p::L,by simp [hL],?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hp
        · exact hLS z hz
      · calc
          8^(n+1)*listTotal C (p::L) = 8^n*(8*listTotal C (p::L)) := by rw [Nat.pow_succ,Nat.mul_assoc]
          _ ≤ 8^n*(15*listTotal C L) := Nat.mul_le_mul_left _ hstep
          _ = 15*(8^n*listTotal C L) := by ring
          _ ≤ 15*(15^n*C.card) := Nat.mul_le_mul_left _ hW
          _ = 15^(n+1)*C.card := by rw [Nat.pow_succ]; ring
  let n := 64*(t+1)
  obtain ⟨L,hL,hLS,hW⟩ := build n
  obtain ⟨f,hf,hgood⟩ := h L hLS
  rw [hL] at hgood
  have hw : 2^(listCorrect f L)≤listTotal C L :=
    Finset.single_le_sum (f := fun g => listWeight g L) (fun _ _ => Nat.zero_le _) hf
  have hpow : 2^n≤2^(64*t) := calc
    _ ≤ C.card^64 := strong_weight_budget hgood hw hW
    _ ≤ (2^t)^64 := Nat.pow_le_pow_left hc 64
    _ = _ := by rw [← Nat.pow_mul,Nat.mul_comm t 64]
  have hlen := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
  dsimp [n] at hlen
  omega

theorem weakLaw_of_concentrated_strongLaw {C F P : Finset (X → Bool)} {S : Sample X}
    (w : (X → Bool) → ℕ) (hw : 0<∑ g∈C,w g)
    (hstrong : ∀ p∈S, 7*(∑ g∈C,w g)≤8*(∑ g∈C.filter (fun g => g p.1=p.2),w g))
    (hFC : F⊆C) (hFP : F⊆P)
    (hhalf : (∑ g∈C,w g)≤2*(∑ g∈F,w g)) : WeakLaw P S := by
  classical
  let v (g : X → Bool) := if g∈F then w g else 0
  have hsum (D : Finset (X → Bool)) : (∑ g∈D,v g)=∑ g∈D∩F,w g := by
    simp [v]
  have htotal : (∑ g∈P,v g)=∑ g∈F,w g := by rw [hsum,Finset.inter_eq_right.mpr hFP]
  refine ⟨v,by rw [htotal]; omega,?_⟩
  intro p hp
  have hbadC : 8*(∑ g∈C.filter (fun g => g p.1≠p.2),w g)≤∑ g∈C,w g := by
    have hh := Finset.sum_filter_add_sum_filter_not C (fun g => g p.1=p.2) w
    have hh' : (∑ g∈C.filter (fun g => g p.1=p.2),w g)+
        (∑ g∈C.filter (fun g => g p.1≠p.2),w g)=∑ g∈C,w g := hh
    have hs := hstrong p hp
    omega
  have hbadF : (∑ g∈F.filter (fun g => g p.1≠p.2),w g)≤
      ∑ g∈C.filter (fun g => g p.1≠p.2),w g :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hFC) (fun _ _ _ => Nat.zero_le _)
  have hgoodF : 3*(∑ g∈F,w g)≤4*(∑ g∈F.filter (fun g => g p.1=p.2),w g) := by
    have hh : (∑ g∈F.filter (fun g => g p.1=p.2),w g)+
        (∑ g∈F.filter (fun g => g p.1≠p.2),w g)=∑ g∈F,w g :=
      Finset.sum_filter_add_sum_filter_not F (fun g => g p.1=p.2) w
    omega
  rw [htotal,hsum]
  have he : P.filter (fun g => g p.1=p.2) ∩ F = F.filter (fun g => g p.1=p.2) := by
    ext g
    simp only [Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hFP h.1,h.2⟩,h.1⟩⟩
  rw [he]
  exact hgoodF

/-- The supports of the law need not be transmitted. Decode simply by
enumerating all learner outputs over subsets of the union key. -/
theorem common_seed_of_concentration {S : Sample X} (A : Sample X → X → Bool)
    {C F : Finset (X → Bool)} {m s : ℕ} (hFC : F⊆C) (hm : F.card≤m)
    (htrain : ∀ g∈F, ∃ T⊆S, T.card≤s ∧ A T=g)
    (w : (X → Bool) → ℕ) (hw : 0<∑ g∈C,w g)
    (hstrong : ∀ p∈S, 7*(∑ g∈C,w g)≤8*(∑ g∈C.filter (fun g => g p.1=p.2),w g))
    (hhalf : (∑ g∈C,w g)≤2*(∑ g∈F,w g)) :
    ∃ K : Sample X, K⊆S ∧ K.card≤m*s ∧
      WeakLaw (subseedPool (fun T => {A T}) K) S := by
  classical
  let T (g : ↑F) := Classical.choose (htrain g.val g.property)
  have hT (g : ↑F) : T g⊆S ∧ (T g).card≤s ∧ A (T g)=g.val :=
    Classical.choose_spec (htrain g.val g.property)
  let K := F.attach.biUnion T
  have hKS : K⊆S := by
    intro p hp
    obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hp
    exact (hT g).1 hg
  have hKc : K.card≤m*s := by
    calc
      _ ≤ ∑ g∈F.attach,(T g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g∈F.attach,s := Finset.sum_le_sum (fun g _ => (hT g).2.1)
      _ = F.card*s := by simp
      _ ≤ m*s := Nat.mul_le_mul_right _ hm
  have hFP : F⊆subseedPool (fun U => {A U}) K := by
    intro f hf
    let g : ↑F := ⟨f,hf⟩
    apply mem_subseedPool_iff.mpr
    refine ⟨T g,fun p hp => Finset.mem_biUnion.mpr ⟨g,Finset.mem_attach _ _,hp⟩,?_⟩
    exact Finset.mem_singleton.mpr (hT g).2.2.symm
  exact ⟨K,hKS,hKc,weakLaw_of_concentrated_strongLaw w hw hstrong hFC hFP hhalf⟩

#print axioms strongLaw_of_weighted_tests
#print axioms common_seed_of_concentration
end SampleCompression.SeedResearch
