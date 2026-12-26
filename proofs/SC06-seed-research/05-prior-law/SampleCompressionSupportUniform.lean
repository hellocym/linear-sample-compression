import SampleCompressionSupportTrace

/-! The incidence bound characterizes, within a universal factor,
the worst VC dimension over all VC-one factors and all Boolean gates. -/
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I : Type} {S : Finset X} {d r : ℕ}

lemma one_patterns {G : Set (X → Bool)} (h : VCAtMost G 1) (T : Finset X) :
    (patterns T G).card ≤ T.card+1 := by
  have sub : (patterns T G).shatterer ⊆ insert ∅ (T.image fun x => {x}) := by
    intro U hu
    obtain ⟨hs,ht⟩ := shatter_patterns hu
    have hh := h _ ht
    by_cases e : U = ∅
    · rw [e]; exact Finset.mem_insert_self _ _
    have he : U.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e); omega
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp he
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨x,hs (Finset.mem_singleton_self _),rfl⟩)
  exact (patterns T G).card_le_card_shatterer.trans ((Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)))

variable [Fintype I] {E : X → Finset I} {G : I → Set (X → Bool)}

lemma shattered_count {f : Table X I} (hs : Shatters (Model E f G) S)
    {T : Finset X} (ht : T ⊆ S) :
    (2:ℚ)^T.card ≤ ∏ i, ((patterns (fiber E T i) (G i)).card:ℚ) := by
  let P (i : I) := patterns (fiber E T i) (G i)
  let C (v : I → Finset X) := label T (combine E f (fun i x => decide (x ∈ v i)))
  have sub : T.powerset ⊆ (Fintype.piFinset P).image C := by
    intro U hu
    have hU := Finset.mem_powerset.mp hu
    obtain ⟨_,⟨g,hg',rfl⟩,he⟩ := hs (fun x => decide (x ∈ U))
    let v (i) := label (fiber E T i) (g i)
    refine Finset.mem_image.mpr ⟨v,Fintype.mem_piFinset.mpr
      (fun i => mem_patterns _ (hg' i)),?_⟩
    ext x
    by_cases hx : x ∈ T
    · have eq : combine E f (fun i x => decide (x ∈ v i)) x = combine E f g x := by
        unfold combine
        apply congrArg (f x)
        funext i
        by_cases hi : i ∈ E x <;> simp [hi,v,label,fiber,hx]
      change x ∈ T.filter _ ↔ x ∈ U
      rw [Finset.mem_filter,eq,he x (ht hx)]
      simp [hx]
    have hnx : x ∉ U := fun h => hx (hU h)
    simp [C,label,hx,hnx]
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_powerset,Fintype.card_piFinset] at hc
  exact_mod_cast hc

lemma model_dense {f : Table X I} (hg : ∀ i, VCAtMost (G i) 1)
    (hs : Shatters (Model E f G) S) : Dense E S := by
  intro T ht
  let P (i : I) := patterns (fiber E T i) (G i)
  have h := shattered_count hs ht
  apply h.trans
  apply prod_mono (fun _ _ => by positivity)
  intro i _
  have hp : (P i).card ≤ degree E T i + 1 := one_patterns (hg i) _
  have he : ((P i).card:ℚ) ≤ (degree E T i : ℚ) + 1 := by exact_mod_cast hp
  unfold volume
  linarith [Nat.cast_nonneg (α := ℚ) (degree E T i)]

theorem upper (h : Bound E d) : UniformVC E d :=
  fun _ hg _ S hs => h S (model_dense hg hs)

#print axioms upper

noncomputable def extend (S : Finset X) (g : S → Bool) (x : X) :=
  if h : x ∈ S then g ⟨x,h⟩ else false

lemma extend_in (g : S → Bool) (x : S) : extend S g x.val = g x := by
  simp [extend,x.property]

lemma extend_vc {H : Set (S → Bool)} (hh : VCAtMost H d) :
    VCAtMost (extend S '' H) d := by
  intro T ht
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨_,⟨g,_,rfl⟩,he⟩ := ht (fun _ => true)
    by_contra hn
    simpa [extend,hn] using he x hx
  have h : Shatters H (T.subtype (· ∈ S)) := by
    intro b
    obtain ⟨_,⟨g,hg,rfl⟩,he⟩ := ht (extend S b)
    refine ⟨g,hg,fun x hx => ?_⟩
    simpa only [extend_in] using he x.val (Finset.mem_subtype.mp hx)
  have hc := hh _ h
  rwa [Finset.card_subtype,Finset.filter_eq_self.mpr (fun _ hx => sub hx)] at hc

omit [Fintype I] in
lemma restrict_uniform (hd : UniformVC E d) (S : Finset X) :
    UniformVC (fun x : S => E x.val) d := by
  intro H hh f T ht
  let a : S ↪ X := Function.Embedding.subtype (· ∈ S)
  let g (x : X) (z : I → Bool) := if h : x ∈ S then f ⟨x,h⟩ z else false
  suffices h : Shatters (Model E g (fun i => extend S '' H i)) (T.map a) by
    simpa only [Finset.card_map] using hd _ (fun i => extend_vc (hh i)) g _ h
  intro b
  obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := ht (fun x => b x.val)
  refine ⟨_,⟨fun i => extend S (v i),fun i => ⟨_,hv i,rfl⟩,rfl⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  change combine E g (fun i => extend S (v i)) y.val = b y.val
  simpa only [combine,g,dite_eq_left y.property,extend_in] using he _ hy

theorem lower (hd : UniformVC E d) : Bound E (64*d) := by
  intro S hs
  let a : S ↪ X := Function.Embedding.subtype (· ∈ S)
  rw [← Finset.card_attach]
  apply finite_lower (restrict_uniform hd S)
  intro T _
  have sub : T.map a ⊆ S := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  have h := hs _ sub
  simp only [volume,degree,Finset.card_map,Finset.filter_map] at h
  exact h

theorem uniform_compress (hd : UniformVC E d) (hr : 0 < r)
    (hl : ∀ i, Compressible (G i) r) (f : Table X I) :
    Compressible (Model E f G) (4096*(r*d)) := by
  rw [show 4096*(r*d) = 64*(r*(64*d)) by ring]
  exact compress (lower hd) hr hl f

#print axioms lower
#print axioms uniform_compress

end SampleCompression.SeedResearch.Support
