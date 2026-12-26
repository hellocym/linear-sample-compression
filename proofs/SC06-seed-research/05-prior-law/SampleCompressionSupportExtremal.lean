import SampleCompressionSupportGrowth

/-! The worst-case ordinary compression size and the worst-case
VC dimension are both equivalent to a finite incidence parameter. -/
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I : Type} {r d k : ℕ} {E : X → Finset I}

theorem vc_from_code {H : Set (X → Bool)} (h : Compressible H k) :
    VCAtMost H (6*k) := by
  intro S hs
  have hu : Compactness.Restrict H S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨f,hf,he⟩ := hs (extend S g)
    refine ⟨f,hf,?_⟩
    funext x
    exact (he _ x.property).trans (extend_in g x)
  have hc := Compactness.compressible_restrict h S
  rw [hu] at hc
  have hf := FiniteTransport.compressible_equiv (Fintype.equivFin S) hc
  have h' : FiniteTransport.PullClass (Fintype.equivFin S) Set.univ = Set.univ := rfl
  rw [h'] at hf
  simpa only [Fintype.card_coe] using full_cube_linear_lower hf

def CodeBound (E : X → Finset I) (r k : ℕ) : Prop :=
  ∀ G : I → Set (X → Bool), (∀ i, Compressible (G i) r) →
    ∀ f : Table X I, Compressible (Model E f G) k

def VCBound (E : X → Finset I) (r d : ℕ) : Prop :=
  ∀ G : I → Set (X → Bool), (∀ i, VCAtMost (G i) r) →
    ∀ f : Table X I, VCAtMost (Model E f G) d

variable [Fintype I]

lemma dense_finite (E : X → Finset I) :
    Bound E ((2*Fintype.card I+3)^2) := by
  intro S hs
  let m := Fintype.card I
  let t := 2*m+3
  by_contra! h
  obtain ⟨T,ht,he⟩ := Finset.exists_subset_card_eq h.le
  change T.card = t^2 at he
  have hb : 1+2*t^2 ≤ 2^(2+2*t) := by
    have h1 : 1 ≤ t := by unfold t; omega
    have h2 : t^2 ≤ (2^t)^2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    rw [pow_add,mul_comm 2 t,pow_mul 2 t 2]
    nlinarith
  have hv (i : I) : volume E T i ≤ (2:ℚ)^(2+2*t) := by
    have hl : degree E T i ≤ t^2 := (Finset.card_filter_le _ _).trans_eq he
    unfold volume
    exact_mod_cast (show 1+2*degree E T i ≤ 2^(2+2*t) by omega)
  have lim := (hs T ht).trans (prod_mono (fun i _ => by linarith [vol_one E T i])
    (fun i _ => hv i))
  rw [he,Finset.prod_const,Finset.card_univ,← pow_mul] at lim
  have bad := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp lim
  change t^2 ≤ (2+2*t)*m at bad
  unfold t at bad
  nlinarith

lemma bounded (E : X → Finset I) (r : ℕ) : ∃ d, CopiesBound E r d :=
  ⟨(2*Fintype.card (I × Fin r)+3)^2,fun _ => dense_finite _⟩

noncomputable def rank (E : X → Finset I) (r : ℕ) := Nat.find (bounded E r)

theorem rank_spec (E : X → Finset I) (r : ℕ) : CopiesBound E r (rank E r) :=
  Nat.find_spec (bounded E r)

theorem extremal (E : X → Finset I) (hr : 0 < r) :
    VCBound E r (8*rank E r) ∧ CodeBound E r (124*rank E r) ∧
    (∀ d, Test E r d → rank E r ≤ 64*d) ∧
    (∀ k, CodeBound E r k → rank E r ≤ 384*k) := by
  refine ⟨fun _ hv => copies_upper (rank_spec E r) hr hv,
    fun _ hc => compress_copies (rank_spec E r) hr hc,?_,?_⟩
  · exact fun _ ht => Nat.find_min' (bounded E r) (copies_lower ht)
  intro k hc
  have ht : Test E r (6*k) := fun G _ hg f => vc_from_code (hc G hg f)
  rw [show 384*k = 64*(6*k) by ring]
  exact Nat.find_min' (bounded E r) (copies_lower ht)

#print axioms vc_from_code
#print axioms extremal

end SampleCompression.SeedResearch.Support
