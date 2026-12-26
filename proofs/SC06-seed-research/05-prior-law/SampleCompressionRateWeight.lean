import SampleCompressionRateEstimates

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Neither the confidence level nor the example weights are inputs
to the decoder. The choice of the retained subset can depend on both. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {k : ℕ}

def Law.accurate (p : Law X) (S : Sample X) (μ : X × Bool → ℝ) (a : ℝ) :=
  ∑ f, if a ≤ agreeMass S μ f then p.prob f else 0

def Weighted (H : Set (X → Bool)) (k l : ℕ) :=
  ∃ q : Sample X → Law X, ∀ S, Realizable H S → ∀ μ, Weights S μ →
    ∀ D : ℕ, 2 ≤ D → ∃ T : Sample X, T ⊆ S ∧ T.card ≤ k ∧
      1 ≤ (D:ℝ)^l * (q T).accurate S μ (1-(D:ℝ)⁻¹)

def failing (q : Sample X → Law X) (S : Sample X) (μ : X × Bool → ℝ)
    (a : ℝ) : Kernel X :=
  fun T f => if a ≤ agreeMass S μ f then 0 else (q T).prob f

lemma failing_support (q : Sample X → Law X) (S : Sample X)
    (μ : X × Bool → ℝ) (a : ℝ) : Restricted S μ a 1 (failing q S μ a) := by
  unfold failing
  constructor
  · intro T f
    split
    · exact le_rfl
    · exact (q T).nonneg f
  · intro T
    apply le_trans _ (q T).total.le
    exact Finset.sum_le_sum fun f _ => by split; exact (q T).nonneg f; exact le_rfl
  · intro T f
    split
    · exact Or.inl rfl
    · exact Or.inr (le_of_not_ge (by assumption))

lemma training_split (q : Sample X → Law X) (S R T : Sample X)
    (μ : X × Bool → ℝ) (a : ℝ) :
    (q T).hit R ≤ survives (failing q S μ a) T R + (q T).accurate S μ a := by
  unfold Law.hit survives failing Law.accurate
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases h : a ≤ agreeMass S μ f <;> by_cases t : Fits f R <;>
    simp [h,t,(q T).nonneg f]

theorem KeyLaw.weighted (h : KeyLaw H k) (hk : 0 < k) : Weighted H k (8*k) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q,fun S hs μ w D hd => ?_⟩
  have pd : (2:ℝ) ≤ D := by exact_mod_cast hd
  have pos : (0:ℝ) < D := by linarith
  have ha : (0:ℝ) ≤ 1-(D:ℝ)⁻¹ := sub_nonneg.mpr ((inv_le_one₀ pos).mpr (by linarith))
  have hz : (2*D:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
  have fr := failing_support q S μ (1-(D:ℝ)⁻¹)
  obtain ⟨R,sub,sz,low⟩ := fr.all_keys w ha (by positivity) hz (D^2*16*k) k
  have hr : Realizable H R := by
    obtain ⟨g,hg,hfit⟩ := hs
    exact ⟨g,hg,fun x b hb => hfit x b (sub hb)⟩
  obtain ⟨T,st,ct,hit⟩ := hq R hr
  have bad := decay_many hd hk (survives_nonneg _ fr.nonneg T R) (low T st ct)
  refine ⟨T,st.trans sub,ct,transfer_weight hd hk sz (Law.hit_pos _ _) ?_ hit
    (training_split q S R T _ _) bad⟩
  apply Finset.sum_nonneg
  intro f _
  split
  · exact (q T).nonneg f
  · exact le_rfl

#print axioms KeyLaw.weighted

end
end SampleCompression.SeedResearch.Rate
