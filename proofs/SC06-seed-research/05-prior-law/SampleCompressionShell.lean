import SampleCompressionPriorTail
import SampleCompressionHalvingRemainder

/-! A single test size on distinct examples suffices. The score need not
be positive and is fixed by the retained seed, not by the sample. -/
namespace SampleCompression.SeedResearch
open SampleCompression.SideInformation
universe u
variable {X : Type u}

noncomputable def shellPredict (Z : Sample X → ℝ) (T : Sample X) (x : X) : Bool :=
  by classical exact decide (Z (insert (x,false) T) ≤ Z (insert (x,true) T))

/-- Only a one-step supermartingale inequality is needed. -/
def ShellScore (Z : Sample X → ℝ) (S : Sample X) (m : ℕ) : Prop := by
  classical
  exact Z ∅ ≤ 1 ∧
    (∀ T ⊆ S, T.card ≤ m → ∀ x, (x,false) ∉ T → (x,true) ∉ T →
      Z (insert (x,false) T) + Z (insert (x,true) T) ≤ 8 * Z T) ∧
    ∀ T ⊆ S, T.card = m+1 → (4:ℝ)^T.card < Z T

theorem shell_correct {H : Set (X → Bool)} {S : Sample X}
    {Z : Sample X → ℝ} {m : ℕ} (hs : Realizable H S) (hz : ShellScore Z S m) :
    ∃ T : Sample X, T ⊆ S ∧ T.card ≤ m ∧ Fits (writeKey (shellPredict Z T) T) S := by
  classical
  let F := S.powerset.filter (fun T => T.card ≤ m+1 ∧ Z T ≤ 4^T.card)
  have he : (∅ : Sample X) ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [hz.1]⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image F Finset.card ⟨_,he⟩
  obtain ⟨ht,hbound,hval⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp ht
  have hcard : T.card ≤ m := by
    have hne : T.card ≠ m+1 := fun h => (hz.2.2 T hsub h).not_ge hval
    omega
  refine ⟨T,hsub,hcard,override_fits hs hsub ?_⟩
  obtain ⟨g,_,hg⟩ := hs
  intro x b hx
  obtain ⟨hxS,hxT⟩ := Finset.mem_sdiff.mp hx
  have hn (c : Bool) : (x,c) ∉ T := by
    intro hh
    have hcb := (hg x c (hsub hh)).symm.trans (hg x b hxS)
    exact hxT (hcb ▸ hh)
  by_contra hm
  have hstep := hz.2.1 T hsub hcard x (hn false) (hn true)
  have hlow : Z (insert (x,b) T) ≤ 4 * Z T := by
    cases b <;> simp [shellPredict] at hm <;> linarith
  have hi := Finset.card_insert_of_notMem hxT
  have hmem : insert (x,b) T ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨hxS,hsub⟩),by omega,?_⟩
    rw [hi,pow_succ]
    linarith
  have hm' := hmax _ hmem
  omega

def SeedShell (H : Set (X → Bool)) (r m : ℕ) : Prop := by
  classical
  exact ∃ Z : Sample X → Sample X → ℝ, ∀ S, Realizable H S →
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ ShellScore (Z K) (S \ K) m

local instance nonemptyShellKeys (U : Sample X) : Nonempty ↥U.powerset :=
  ⟨⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩

/-- K and T are disjoint, so one marker per point identifies both parts. -/
theorem shell_side {H : Set (X → Bool)} {r m : ℕ} (h : SeedShell H r m) :
    SideCompressible H (r+m) (r+m) := by
  classical
  obtain ⟨Z,hZ⟩ := h
  let rank (U : Sample X) (hu : U.card ≤ r+m) : ↥U.powerset ↪ Fin (2^(r+m)) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
      rw [Fintype.card_coe,Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) hu))
  let dec (a : Sample X × Fin (2^(r+m))) : X → Bool :=
    if hu : a.1.card ≤ r+m then
      let K := (Function.invFun (rank a.1 hu) a.2).val
      let T := a.1 \ K
      writeKey (writeKey (shellPredict (Z K) T) T) K
    else fun _ => false
  have pick : ∀ S, Realizable H S → ∃ a : Sample X × Fin (2^(r+m)),
      a.1 ⊆ S ∧ a.1.card ≤ r+m ∧ Fits (dec a) S := by
    intro S hs
    obtain ⟨K,hk,hkc,hz⟩ := hZ S hs
    have hr : Realizable H (S \ K) := by
      obtain ⟨g,hg,hfit⟩ := hs
      exact ⟨g,hg,fun x b hb => hfit x b (Finset.mem_sdiff.mp hb).1⟩
    obtain ⟨T,ht,htc,hfit⟩ := shell_correct hr hz
    let U := K ∪ T
    have hu : U.card ≤ r+m := (Finset.card_union_le _ _).trans (Nat.add_le_add hkc htc)
    let key : ↥U.powerset := ⟨K,Finset.mem_powerset.mpr Finset.subset_union_left⟩
    have hd : U \ K = T := by
      ext z
      constructor
      · intro ha
        obtain ⟨hb,hc⟩ := Finset.mem_sdiff.mp ha
        exact (Finset.mem_union.mp hb).resolve_left hc
      · exact fun hz' => Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_right _ hz',(Finset.mem_sdiff.mp (ht hz')).2⟩
    refine ⟨(U,rank U hu key),Finset.union_subset hk (ht.trans Finset.sdiff_subset),hu,?_⟩
    dsimp only [dec]
    rw [dite_eq_left hu, Function.leftInverse_invFun (rank U hu).injective key]
    change Fits (writeKey (writeKey (shellPredict (Z K) (U \ K)) (U \ K)) K) S
    rw [hd]
    exact override_fits hs hk hfit
  refine ⟨fun S => if hs : Realizable H S then Classical.choose (pick S hs) else (∅,0),dec,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

theorem shell_compress {H : Set (X → Bool)} {r m : ℕ} (h : SeedShell H r m) :
    Compressible H (12*(r+m)+3) := by
  apply compressible_mono (eliminate_all SampleCompression.FiniteTransport.bit_elimination
    (shell_side h))
  omega

/-- Only the residual shell of size m+1 is tested. No weighted quantifier. -/
def ShellPrior (H : Set (X → Bool)) (r m B : ℕ) : Prop := by
  classical
  exact ∃ (C : Sample X → Finset (X → Bool)) (p : Sample X → (X → Bool) → ℝ),
    ∀ S, Realizable H S → ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r ∧ NormalPrior (C K) (p K) ∧
      ∀ T ⊆ S \ K, T.card = m+1 →
        1 ≤ (2:ℝ)^B * ∑ g ∈ (C K).filter (fun g => 7*T.card ≤ 8*(correctPoints g T).card),p K g

noncomputable def shellTotal (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (T : Sample X) : ℝ := ∑ g ∈ C, p g * 7^(correctPoints g T).card

lemma shell_children [DecidableEq X] (C : Finset (X → Bool)) (p : (X → Bool) → ℝ)
    (T : Sample X) (x : X) (hf : (x,false) ∉ T) (ht : (x,true) ∉ T) :
    shellTotal C p (insert (x,false) T) + shellTotal C p (insert (x,true) T) =
      8 * shellTotal C p T := by
  classical
  unfold shellTotal
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have ha : (x,false) ∉ correctPoints g T := fun h => hf (Finset.mem_filter.mp h).1
  have hb : (x,true) ∉ correctPoints g T := fun h => ht (Finset.mem_filter.mp h).1
  cases e : g x <;>
    simp [correctPoints,Finset.filter_insert,e,Finset.card_insert_of_notMem,
      show (x,false) ∉ T.filter (fun z => g z.1 = z.2) from ha,
      show (x,true) ∉ T.filter (fun z => g z.1 = z.2) from hb,pow_succ] <;> ring

set_option maxRecDepth 4096 in
lemma seven_gain {n c B : ℕ} (hn : 11*B < 5*n) (hc : 7*n ≤ 8*c) :
    (4:ℝ)^n * 2^B < 7^c := by
  have big : (2:ℝ)^216 ≤ 7^77 := by norm_num
  have ex : (2*n+B)*77 < 216*c := by omega
  have h : ((4:ℝ)^n * 2^B)^77 < ((7:ℝ)^c)^77 := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_mul, ← pow_mul]
    calc
      _ < (2:ℝ)^(216*c) := pow_lt_pow_right₀ (by norm_num) ex
      _ ≤ 7^(c*77) := by
        rw [Nat.mul_comm c 77, pow_mul, pow_mul]
        exact pow_le_pow_left₀ (by positivity) big _
  exact lt_of_not_ge (fun hle => h.not_ge (pow_le_pow_left₀ (by positivity) hle _))

theorem shell_of_prior {H : Set (X → Bool)} {r m B : ℕ} (h : ShellPrior H r m B)
    (hm : 11*B < 5*(m+1)) : SeedShell H r m := by
  classical
  obtain ⟨C,p,hp⟩ := h
  refine ⟨fun K => shellTotal (C K) (p K),?_⟩
  intro S hs
  obtain ⟨K,hk,hkc,hp',ht⟩ := hp S hs
  refine ⟨K,hk,hkc,?_,?_,?_⟩
  · simp [shellTotal,correctPoints,hp'.2]
  · intro T _ _ x hf ht'
    exact (shell_children (C K) (p K) T x hf ht').le
  intro T hsub hc
  let E := (C K).filter (fun g => 7*T.card ≤ 8*(correctPoints g T).card)
  let a := (7*T.card + 7) / 8
  have ha : 7*T.card ≤ 8*a := by unfold a; omega
  have hh := seven_gain (B := B) (by omega) ha
  have hmass : 1 ≤ (2:ℝ)^B * ∑ g ∈ E,p K g := ht T hsub hc
  have hpos : 0 < ∑ g ∈ E,p K g := by
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2^B) hn
    linarith
  calc
    (4:ℝ)^T.card ≤ 4^T.card * (2^B * ∑ g ∈ E,p K g) :=
      le_mul_of_one_le_right (by positivity) hmass
    _ < 7^a * ∑ g ∈ E,p K g := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hh hpos
    _ ≤ ∑ g ∈ E, p K g * 7^(correctPoints g T).card := by
      rw [mul_comm,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨hg',he⟩ := Finset.mem_filter.mp hg
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by unfold a; omega))
        (hp'.1 g hg')
    _ ≤ shellTotal (C K) (p K) T := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      exact fun g hg _ => mul_nonneg (hp'.1 g hg) (by positivity)

theorem compressible_of_shell_prior {H : Set (X → Bool)} {r B : ℕ}
    (h : ShellPrior H r (11*B/5) B) : Compressible H (12*(r+11*B/5)+3) :=
  shell_compress (shell_of_prior h (by omega))

theorem weighted_implies_shell {H : Set (X → Bool)} {r B : ℕ} (m : ℕ)
    (h : TailSeedPool H r B) : ShellPrior H r m B := by
  classical
  obtain ⟨C,p,hp⟩ := h
  refine ⟨C,p,?_⟩
  intro S hs
  obtain ⟨K,hk,hkc,hp',ht⟩ := hp S hs
  refine ⟨K,hk,hkc,hp',?_⟩
  intro T hT hc
  have sub : T ⊆ S := hT.trans Finset.sdiff_subset
  have hpos : (0:ℝ) < T.card := by rw [hc]; positivity
  let w : X × Bool → ℝ := fun z => if z ∈ T then (T.card:ℝ)⁻¹ else 0
  have hw : ∑ z ∈ S, w z = 1 := by
    rw [← Finset.sum_subset sub (by intro z _ hn; simp [w,hn])]
    simp [w, hpos.ne']
  have ho (z : X × Bool) (_ : z ∈ S) : 0 ≤ w z := by
    unfold w
    split <;> positivity
  refine (ht w ho hw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro g hg
    obtain ⟨hgc,he⟩ := Finset.mem_filter.mp hg
    apply Finset.mem_filter.mpr
    refine ⟨hgc,?_⟩
    have hsum : weightedErr S w g +
        ((correctPoints g T).card:ℝ) * (T.card:ℝ)⁻¹ = 1 := by
      unfold weightedErr
      rw [← Finset.sum_subset sub (f := fun z => if g z.1 ≠ z.2 then w z else 0)
        (by intro z _ hn; simp [w,hn])]
      have hh : ((correctPoints g T).card:ℝ) * (T.card:ℝ)⁻¹ =
          ∑ z ∈ T, if g z.1 = z.2 then (T.card:ℝ)⁻¹ else 0 := by
        rw [← Finset.sum_filter]
        simp [correctPoints]
      have hwT : ∑ z ∈ T, w z = 1 := (Finset.sum_subset sub
        (f := w) (by intro z _ hn; simp [w,hn])).trans hw
      rw [hh,← Finset.sum_add_distrib,← hwT]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases e : g z.1 = z.2 <;> simp [w,hz,e]
    have hratio : (7:ℝ)/8 ≤ ((correctPoints g T).card:ℝ) / (T.card:ℝ) := by
      rw [div_eq_mul_inv ((correctPoints g T).card:ℝ)]
      linarith
    have hreal : (7:ℝ)*T.card ≤ 8*((correctPoints g T).card:ℝ) := by
      have hh := (le_div_iff₀ hpos).mp hratio
      linarith
    exact_mod_cast hreal
  · intro g hg _
    exact hp'.1 g (Finset.mem_filter.mp hg).1

theorem improved_tail_compression {H : Set (X → Bool)} {r B : ℕ}
    (h : TailSeedPool H r B) : Compressible H (12*(r+11*B/5)+3) :=
  compressible_of_shell_prior (weighted_implies_shell _ h)

/-- The unresolved part is choosing one table for all samples, with a linear
seed and a linear test size, even allowing signed scores. -/
def FiniteShellConstruction : Prop :=
  ∃ a b : ℕ, ∀ (X : Type u), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
    0 < d → VCAtMost H d → SeedShell H (a*d) (b*d)

theorem finite_shell_iff_linear :
    FiniteShellConstruction.{u} ↔ LinearSampleCompression.{u} := by
  classical
  constructor
  · rintro ⟨a,b,h⟩
    apply Compactness.linear_iff_finite.mpr
    refine ⟨12*(a+b)+3,?_⟩
    intro X hf H d hd
    by_cases hz : d = 0
    · subst d
      simpa using compress_zero hd
    apply compressible_mono (shell_compress (h X hf H d (by omega) hd))
    calc
      _ ≤ 12*(a*d+b*d)+3*d := by omega
      _ = _ := by ring
  · rintro ⟨a,h⟩
    refine ⟨a,0,?_⟩
    intro X _ H d _ hd
    obtain ⟨enc,dec,hok⟩ := h X H d hd
    have hh : ShellPrior H (a*d) 0 0 := by
      refine ⟨fun K => {dec K},fun _ _ => 1,?_⟩
      intro S hs
      obtain ⟨hsub,hcard,hfit⟩ := hok S hs
      refine ⟨enc S,hsub,hcard,⟨by simp,by simp⟩,?_⟩
      intro T hT _
      have he : correctPoints (dec (enc S)) T = T :=
        Finset.filter_eq_self.mpr (fun z hz => hfit z.1 z.2 (Finset.mem_sdiff.mp (hT hz)).1)
      simp
      refine ⟨dec (enc S),Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,?_⟩⟩
      rw [he]
      omega
    rw [Nat.zero_mul]
    exact shell_of_prior hh (by decide)

#print axioms shell_correct
#print axioms shell_compress
#print axioms compressible_of_shell_prior
#print axioms improved_tail_compression
#print axioms finite_shell_iff_linear

end SampleCompression.SeedResearch
