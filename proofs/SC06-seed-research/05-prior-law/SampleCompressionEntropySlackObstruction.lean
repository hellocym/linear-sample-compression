import SampleCompressionSubquadraticBudget

/-! A switch can hide a large entropy reservoir behind small error slack.
This is an obstruction to simply enlarging an existing last-scale capacity
condition, not a compression lower bound. Observing the switch removes
the reservoir in this example. -/
namespace SampleCompression.SeedResearch
universe u
open scoped BigOperators

noncomputable def rowEntropy {I : Type u} [Fintype I] (p : I → ℝ) : ℝ :=
  ∑ i, -p i * Real.log (p i)

theorem neg_mul_log_le_one {x : ℝ} (hx : 0≤x) : -x*Real.log x≤1 := by
  rcases hx.eq_or_lt with he | hp
  · simp [← he]
  · have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hh
    have h := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at h
    linarith

/-- Entropy of an unnormalized law of mass s on N possible values. -/
theorem partial_entropy_le {I : Type u} [Fintype I] [Nonempty I]
    (p : I → ℝ) (hp : ∀ i,0≤p i) :
    rowEntropy p ≤ -(∑ i,p i)*Real.log (∑ i,p i)+(∑ i,p i)*Real.log (Fintype.card I) := by
  classical
  let s := ∑ i,p i
  let N : ℝ := Fintype.card I
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<Fintype.card I from Fintype.card_pos)
  have hs : 0≤s := Finset.sum_nonneg (fun i _ => hp i)
  change rowEntropy p≤-s*Real.log s+s*Real.log N
  rcases hs.eq_or_lt with he | hs'
  · have hz (i : I) : p i=0 := by
      have h := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => hp j) (Finset.mem_univ i)
      exact le_antisymm (h.trans_eq he.symm) (hp i)
    simp [rowEntropy,hz,← he]
  · let q := s/N
    have hq : 0<q := div_pos hs' hN
    have hpt (i : I) : -p i*Real.log (p i)≤q-p i-p i*Real.log q := by
      rcases (hp i).eq_or_lt with he | hi
      · simp [← he,hq.le]
      · have hh := Real.log_le_sub_one_of_pos (div_pos hq hi)
        rw [Real.log_div hq.ne' hi.ne'] at hh
        have h := mul_le_mul_of_nonneg_left hh hi.le
        have hc : p i*(q/p i-1)=q-p i := by field_simp [hi.ne']
        rw [hc] at h
        linarith
    calc
      _ ≤ ∑ i,(q-p i-p i*Real.log q) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = -s*Real.log q := by
        rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change N*q-s-s*Real.log q = _
        have h : N*q=s := by dsimp [q]; field_simp
        rw [h]
        ring
      _ = _ := by dsimp [q]; rw [Real.log_div hs'.ne' hN.ne']; ring

/-- The full row entropy is bounded by the mass of the active branch
times its log-cardinality, plus a uniform constant for the binary switch. -/
theorem switch_mass_entropy_upper {I : Type u} [Fintype I] [Nonempty I]
    (p : Option I → ℝ) (hp : ∀ i,0≤p i)
    {δ : ℝ} (hδ : ∑ i : I,p (some i)≤δ) :
    rowEntropy p≤2+δ*Real.log (Fintype.card I) := by
  classical
  let s := ∑ i : I,p (some i)
  have hlog : 0≤Real.log (Fintype.card I : ℝ) := Real.log_nonneg (by
    exact_mod_cast Fintype.card_pos)
  have hs : 0≤s := Finset.sum_nonneg (fun i _ => hp (some i))
  have hb := neg_mul_log_le_one (hp none)
  have ha := neg_mul_log_le_one hs
  have hi := partial_entropy_le (fun i : I => p (some i)) (fun i => hp (some i))
  have hmm := mul_le_mul_of_nonneg_right hδ hlog
  unfold rowEntropy at *
  rw [Fintype.sum_option]
  linarith

noncomputable def switchUniform {I : Type u} [Fintype I] (δ : ℝ) : Option I → ℝ
  | none => 1-δ
  | some _ => δ/(Fintype.card I : ℝ)

theorem switchUniform_law {I : Type u} [Fintype I] [Nonempty I]
    {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1) :
    (∀ i,0≤switchUniform (I:=I) δ i) ∧ (∑ i,switchUniform (I:=I) δ i)=1 ∧
      (∑ i : I,switchUniform δ (some i))=δ := by
  classical
  have hN : 0<(Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (∑ i : I,switchUniform δ (some i))=δ := by
    simp only [switchUniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  refine ⟨?_,?_,hs⟩
  · intro i
    cases i with
    | none => exact sub_nonneg.mpr hδ'
    | some i => exact div_nonneg hδ hN.le
  · rw [Fintype.sum_option,hs]
    simp [switchUniform]

theorem switchUniform_entropy_lower {I : Type u} [Fintype I] [Nonempty I]
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    δ*Real.log (Fintype.card I)≤rowEntropy (switchUniform (I:=I) δ) := by
  classical
  let N : ℝ := Fintype.card I
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<Fintype.card I from Fintype.card_pos)
  have hbase : 0≤-(1-δ)*Real.log (1-δ) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  have hactive : 0≤-δ*Real.log δ :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hδ.le hδ'.le)
  unfold rowEntropy
  rw [Fintype.sum_option]
  simp only [switchUniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change δ*Real.log N≤-(1-δ)*Real.log (1-δ)+N*(-(δ/N)*Real.log (δ/N))
  rw [Real.log_div hδ.ne' hN.ne']
  have he : N*(-(δ/N)*(Real.log δ-Real.log N))=-δ*Real.log δ+δ*Real.log N := by
    field_simp
    ring
  rw [he]
  linarith

abbrev SwitchDomain (d n : ℕ) := Option (Fin d×Fin n)
abbrev SwitchIndex (d n : ℕ) := Option (Fin d→Fin n)

def switchRow {d n : ℕ} (i : SwitchIndex d n) (x : SwitchDomain d n) : Bool :=
  match i,x with
  | none,_ => false
  | some _,none => true
  | some f,some (j,k) => decide (f j=k)

def SwitchClass (d n : ℕ) : Set (SwitchDomain d n → Bool) := Set.range (@switchRow d n)

/-- The gated product has VC dimension at most d, even with the extra
gate coordinate, for d>=1. -/
theorem switchClass_vc (d n : ℕ) (hd : 0<d) : VCAtMost (SwitchClass d n) d := by
  classical
  intro A hA
  by_cases hgate : none∈A
  · have hsub : A⊆{none} := by
      intro x hx
      cases x with
      | none => simp
      | some p =>
        let lab (x : SwitchDomain d n) : Bool := if x=none then false else true
        obtain ⟨g,⟨i,rfl⟩,hfit⟩ := hA lab
        cases i with
        | none => have hh := hfit (some p) hx; simp [switchRow,lab] at hh
        | some f => have hh := hfit none hgate; simp [switchRow,lab] at hh
    have hcard : A.card≤1 := by simpa using Finset.card_le_card hsub
    omega
  · obtain ⟨g,⟨i,rfl⟩,hfit⟩ := hA (fun _ => true)
    cases i with
    | none =>
      have hzero : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
        have hh := hfit x hx
        simp [switchRow] at hh)
      simp [hzero]
    | some f =>
      let B := Finset.univ.image (fun j : Fin d => (some (j,f j) : SwitchDomain d n))
      have hsub : A⊆B := by
        intro x hx
        cases x with
        | none => exact (hgate hx).elim
        | some p =>
          rcases p with ⟨j,k⟩
          have he : f j=k := by simpa [switchRow] using hfit (some (j,k)) hx
          exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [he]⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem switchRow_injective (d n : ℕ) : Function.Injective (@switchRow d n) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b => have hh := congrFun h none; simp [switchRow] at hh
  | some a =>
    cases j with
    | none => have hh := congrFun h none; simp [switchRow] at hh
    | some b =>
      congr
      funext k
      have hh := congrFun h (some (k,a k))
      have hb : b k=a k := by simpa [switchRow] using hh
      exact hb.symm

noncomputable def switchError {d n : ℕ} (p : SwitchIndex d n → ℝ) (x : SwitchDomain d n) :=
  ∑ i,if switchRow i x then p i else 0

theorem switch_error_gate {d n : ℕ} (p : SwitchIndex d n → ℝ) :
    switchError p none = ∑ i : Fin d→Fin n,p (some i) := by
  classical
  rw [switchError,Fintype.sum_option]
  simp [switchRow]

theorem switch_error_le_mass {d n : ℕ} (p : SwitchIndex d n → ℝ)
    (hp : ∀ i,0≤p i) (x : SwitchDomain d n) :
    switchError p x≤∑ i : Fin d→Fin n,p (some i) := by
  classical
  have h0 : switchRow (none : SwitchIndex d n) x=false := rfl
  rw [switchError,Fintype.sum_option,h0]
  simp only [Bool.false_eq_true,ite_false,zero_add]
  apply Finset.sum_le_sum
  intro i _
  split <;> simp [hp]

theorem switched_product_entropy_upper {d n : ℕ} (hn : 0<n)
    (p : SwitchIndex d n → ℝ) (hp : ∀ i,0≤p i) {δ : ℝ}
    (hδ : switchError p none≤δ) :
    rowEntropy p≤2+δ*d*Real.log n := by
  classical
  let _ : Nonempty (Fin d→Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  have hm := switch_mass_entropy_upper p hp (switch_error_gate p ▸ hδ)
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hm
  linarith

theorem switched_product_entropy_witness {d n : ℕ} (hn : 0<n) {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) :
    ∃ p : SwitchIndex d n → ℝ,(∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
      (∀ x,switchError p x≤δ) ∧ δ*d*Real.log n≤rowEntropy p := by
  classical
  let _ : Nonempty (Fin d→Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  let p := switchUniform (I:=Fin d→Fin n) δ
  obtain ⟨hp,ht,hm⟩ := switchUniform_law (I:=Fin d→Fin n) hδ.le hδ'.le
  refine ⟨p,hp,ht,fun x => (switch_error_le_mass p hp x).trans_eq hm,?_⟩
  have hh := switchUniform_entropy_lower (I:=Fin d→Fin n) hδ hδ'
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hh
  linarith

/-- At logarithmically small slack the entropy is linear, while the
same class at a fixed positive slack permits order d log d entropy. -/
theorem switched_slack_gap {d : ℕ} (hd : 1<d) :
    (∀ p : SwitchIndex d d → ℝ,(∀ i,0≤p i) →
      switchError p none≤1/Real.log d → rowEntropy p≤2+d) ∧
    ∃ p : SwitchIndex d d → ℝ,(∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
      (∀ x,switchError p x≤1/64) ∧ (d:ℝ)*Real.log d/64≤rowEntropy p := by
  have hn : 0<d := by omega
  have hlog : 0<Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast hd)
  refine ⟨?_,?_⟩
  · intro p hp h
    have hbound := switched_product_entropy_upper hn p hp h
    have he : 1/Real.log (d:ℝ)*d*Real.log d=d := by field_simp
    rw [he] at hbound
    exact hbound
  · obtain ⟨p,hp,ht,he,hh⟩ := switched_product_entropy_witness (d:=d) (n:=d) hn
      (δ:=(1:ℝ)/64) (by norm_num) (by norm_num)
    exact ⟨p,hp,ht,he,by linarith⟩

/-- The simple gate is repairable: fixing its old trace to always zero
forces the law to be a point mass, regardless of the enlarged slack. -/
theorem switch_gate_fixed_entropy_zero {d n : ℕ} (p : SwitchIndex d n → ℝ)
    (hp : ∀ i,0≤p i) (ht : (∑ i,p i)=1) (hgate : switchError p none=0) :
    rowEntropy p=0 := by
  classical
  rw [switch_error_gate] at hgate
  have hz (i : Fin d→Fin n) : p (some i)=0 := by
    have hh := Finset.single_le_sum
      (fun j (_ : j∈Finset.univ) => hp (some j)) (Finset.mem_univ i)
    rw [hgate] at hh
    exact le_antisymm hh (hp (some i))
  rw [Fintype.sum_option,hgate,add_zero] at ht
  rw [rowEntropy,Fintype.sum_option,ht]
  simp [hz]

#print axioms switched_slack_gap
#print axioms switch_gate_fixed_entropy_zero

#print axioms switch_mass_entropy_upper
#print axioms switchUniform_entropy_lower
#print axioms switchClass_vc
#print axioms switchRow_injective
#print axioms switched_product_entropy_upper
#print axioms switched_product_entropy_witness
end SampleCompression.SeedResearch
