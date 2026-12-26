import SampleCompressionProbeCompression

/-! Total equality-query classes. Different inputs can use different
subsets, masks and Boolean gates, with arbitrary behavior on multiple hits. -/
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
variable {I X A : Type} {q d : ℕ}
variable {E : X → Finset I} {a : X → I → A} {gate : X → (I → Bool) → Bool}

def Sensitive (E : X → Finset I) (gate : X → (I → Bool) → Bool) : Prop :=
  ∀ x i, i ∈ E x → gate x (fun j => decide (j = i)) ≠ gate x (fun _ => false)

noncomputable def literal (a : X → I → A) (i : I) (v : A) (x : X) :=
  decide (a x i = v)

noncomputable def literals (a : X → I → A) (i : I) : Set (X → Bool) := Set.range (literal a i)

lemma literal_one (a : X → I → A) (i : I) : Compressible (literals a i) 1 := by
  let out (K : Sample X) (x : X) := decide (∃ z, (z,true) ∈ K ∧ a z i = a x i)
  have pick (S : Sample X) (h : Realizable (literals a i) S) :
      ∃ K ⊆ S, K.card ≤ 1 ∧ Fits (out K) S := by
    obtain ⟨_,⟨v,rfl⟩,hv⟩ := h
    by_cases pos : ∃ x, (x,true) ∈ S
    · obtain ⟨z,hz⟩ := pos
      have eq : a z i = v := of_decide_eq_true (hv _ _ hz)
      refine ⟨{(z,true)},Finset.singleton_subset_iff.mpr hz,by simp,?_⟩
      intro x b hx
      simpa [out,literal,eq,eq_comm] using hv x b hx
    refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    rintro x (_|_) hx
    · simp [out]
    exact (pos ⟨x,hx⟩).elim
  refine ⟨fun S => if hs : Realizable (literals a i) S then Classical.choose (pick S hs)
    else ∅,out,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

noncomputable def row (E : X → Finset I) (a : X → I → A)
    (gate : X → (I → Bool) → Bool) (v : I → A) :=
  combine E gate (fun i => literal a i (v i))

noncomputable def family (E : X → Finset I) (a : X → I → A) (gate : X → (I → Bool) → Bool) :=
  Set.range (row E a gate)

lemma family_eq : family E a gate = Model E gate (literals a) := by
  ext f
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨fun i => literal a i (v i),fun i => ⟨_,rfl⟩,rfl⟩
  rintro ⟨u,hu,rfl⟩
  choose v hv using hu
  exact ⟨v,congrArg (combine E gate) (funext hv)⟩

lemma literal_rich (tok : Option (Fin q) ↪ A)
    (hm : ∀ x (p : I → Option (Fin q)), ∃ z, E z = E x ∧ ∀ i ∈ E x, a z i = tok (p i))
    (hs : Sensitive E gate) :
    Rich E (fun v : I → Fin q => row E a gate (fun i => tok (some (v i)))) := by
  intro x p hp
  obtain ⟨z,he,ha⟩ := hm x p
  refine ⟨z,gate z (fun _ => false),?_⟩
  intro v hu
  let b (i : I) := if i ∈ E z then literal a i (tok (some (v i))) z else false
  have whereHit (i) (hi : Hit p v i) : i ∈ E z := by
    rw [he]
    exact hp i (by rw [show p i = _ from hi]; simp)
  have ie (i : I) : b i = true ↔ Hit p v i := by
    by_cases hi : i ∈ E z
    · simp [b,hi,literal,ha i (he ▸ hi),tok.injective.eq_iff,Hit]
    have hn : ¬ Hit p v i := fun h => hi (whereHit _ h)
    simp only [b,ite_eq_right hi,Bool.false_eq_true,hn]
  change gate z b ≠ _ ↔ _
  constructor
  · intro h
    by_contra! hnone
    have eq : b = (fun _ => false) := by
      funext i
      exact Bool.eq_false_iff.mpr (fun h => hnone i ((ie i).mp h))
    exact h (congrArg (gate z) eq)
  rintro ⟨i,hi⟩
  have eq : b = fun j => decide (j = i) := by
    funext j
    exact Bool.eq_iff_iff.mpr ((ie j).trans (by
      rw [decide_eq_true_eq]
      exact ⟨fun hj => hu _ _ hj hi,fun h => h.symm ▸ hi⟩))
  rw [eq]
  exact hs z i (whereHit _ hi)

variable [Fintype I]

theorem equality_compress (tok : Option (Fin q) ↪ A) (hq : 2 ≤ q)
    (hm : ∀ x (p : I → Option (Fin q)), ∃ z, E z = E x ∧ ∀ i ∈ E x, a z i = tok (p i))
    (hcap : ∀ x, q < (E x).card → ∃ B : Finset A, (∀ v, v ∈ B) ∧ B.card ≤ q+2)
    (hs : Sensitive E gate) (hd : VCAtMost (family E a gate) d) :
    Compressible (family E a gate) (120*d) := by
  have lim : ∀ x, q < (E x).card → Small (literals a) q 1 := by
    intro x hx i
    obtain ⟨B,hB,hc⟩ := hcap x hx
    refine ⟨B.image (literal a i),?_,Finset.card_image_le.trans (by simpa using hc)⟩
    rintro _ ⟨v,rfl⟩
    exact Finset.mem_image_of_mem _ (hB v)
  have h := compress hd (literal_rich tok hm hs) hq (fun _ => ⟨_,rfl⟩)
    lim (by decide) (literal_one a) gate
  simpa only [family_eq,one_mul] using h

/-- No cap or probe assumptions remain for the full mask domain.
A symbol in Option (Fin q) is allowed to be the target value as well. -/
theorem full_masks {T : Type} (F : T → Finset I) (hq : 2 ≤ q)
    (op : (T × (I → Option (Fin q))) → (I → Bool) → Bool)
    (hs : Sensitive (fun x => F x.1) op)
    (hd : VCAtMost (family (fun x => F x.1) Prod.snd op) d) :
    Compressible (family (fun x => F x.1) Prod.snd op) (120*d) := by
  apply equality_compress (Function.Embedding.refl _) hq _ _ hs hd
  · exact fun x p => ⟨(x.1,p),rfl,fun _ _ => rfl⟩
  exact fun _ _ => ⟨Finset.univ,Finset.mem_univ,by simp⟩

#print axioms literal_one
#print axioms literal_rich
#print axioms equality_compress
#print axioms full_masks

end SampleCompression.SeedResearch.Probe
