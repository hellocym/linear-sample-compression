import SampleCompressionProbeCount

/-! Independent probes. To distinguish permutations it suffices to
prescribe responses only on inputs with at most one match. -/
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
variable {I X : Type} {q : ℕ} {g : (I → Fin q) → X → Bool} {E : X → Finset I}
variable {U V : Finset I} {T W : Finset X}

/-- An assignment on U can force each labeling on T regardless
of every parameter outside U. -/
def Forces (g : (I → Fin q) → X → Bool) (U : Finset I) (T : Finset X) : Prop :=
  ∀ b : X → Bool, ∃ v : I → Fin q, ∀ w : I → Fin q,
    (∀ i ∈ U, w i = v i) → ∀ x ∈ T, g w x = b x

lemma Forces.bound {H : Set (X → Bool)} {d : ℕ} (h : Forces g U T)
    (hg : ∀ v, g v ∈ H) (hd : VCAtMost H d) : T.card ≤ d := by
  apply hd
  intro b
  obtain ⟨v,hv⟩ := h b
  exact ⟨g v,hg v,hv v (fun _ _ => rfl)⟩

lemma Forces.join (h : Forces g U T) (k : Forces g V W) (dis : Disjoint U V) :
    Forces g (U ∪ V) (T ∪ W) ∧ (T ∪ W).card = T.card + W.card := by
  have combine (a b : X → Bool) :
      ∃ v : I → Fin q, ∀ w : I → Fin q, (∀ i ∈ U ∪ V, w i = v i) →
      (∀ x ∈ T, g w x = a x) ∧ (∀ x ∈ W, g w x = b x) := by
    obtain ⟨v,hv⟩ := h a
    obtain ⟨u,hu⟩ := k b
    refine ⟨fun i => if i ∈ U then v i else u i,fun w hw => ⟨hv w ?_,hu w ?_⟩⟩
    · exact fun i hi => (hw i (Finset.mem_union_left _ hi)).trans (ite_eq_left hi)
    exact fun i hi => (hw i (Finset.mem_union_right _ hi)).trans
      (ite_eq_right (Finset.disjoint_left.mp dis.symm hi))
  constructor
  · intro b
    obtain ⟨v,hv⟩ := combine b b
    exact ⟨v,fun w hw x hx => (Finset.mem_union.mp hx).elim
      ((hv w hw).1 x) ((hv w hw).2 x)⟩
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro x hx hw
  obtain ⟨v,hv⟩ := combine (fun _ => false) (fun _ => true)
  obtain ⟨h1,h2⟩ := hv v (fun _ _ => rfl)
  exact Bool.false_ne_true ((h1 x hx).symm.trans (h2 x hw))

def Hit (p : I → Option (Fin q)) (v : I → Fin q) (i : I) := p i = some (v i)

/-- For every mask supported in one edge, some query distinguishes
zero from one match. Its output on two or more matches is arbitrary. -/
def Rich (E : X → Finset I) (g : (I → Fin q) → X → Bool) : Prop :=
  ∀ x (p : I → Option (Fin q)), (∀ i, p i ≠ none → i ∈ E x) →
    ∃ z c, ∀ v, (∀ i j, Hit p v i → Hit p v j → i = j) →
      (g v z ≠ c ↔ ∃ i, Hit p v i)

lemma unique_bool {a b c : Bool} (h : a ≠ c ↔ b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma one (hr : Rich E g) (hq : 2 ≤ q) {i : I} {x : X} (hi : i ∈ E x) :
    ∃ z, Forces g {i} {z} := by
  let a : Fin q := ⟨0,by omega⟩
  let b : Fin q := ⟨1,by omega⟩
  let p (j : I) := if j = i then some a else none
  obtain ⟨z,c,hz⟩ := hr x p (by
    intro j hj
    by_cases e : j = i
    · exact e ▸ hi
    simp [p,e] at hj)
  have hit (w : I → Fin q) (j) : Hit p w j ↔ j = i ∧ a = w j := by
    by_cases e : j = i <;> simp [p,Hit,e]
  refine ⟨z,fun r => ⟨fun _ => if r z ≠ c then a else b,?_⟩⟩
  intro w hw y hy
  obtain rfl := Finset.mem_singleton.mp hy
  apply unique_bool (c := c)
  rw [hz w (fun j l hj hl => ((hit w j).mp hj).1.trans ((hit w l).mp hl).1.symm)]
  simp only [hit,exists_eq_left,hw i (Finset.mem_singleton_self _)]
  have ne : a ≠ b := by simp [a,b]
  split <;> simp_all only [ne_eq,not_false_eq_true]

theorem all_coords (hr : Rich E g) (hq : 2 ≤ q) (U : Finset I)
    (hu : ∀ i ∈ U, ∃ x, i ∈ E x) : ∃ T, Forces g U T ∧ T.card = U.card := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨∅,fun _ => ⟨fun _ => ⟨0,by omega⟩,by simp⟩,rfl⟩
  | @insert i U hi ih =>
    obtain ⟨x,hx⟩ := hu i (Finset.mem_insert_self _ _)
    obtain ⟨z,hz⟩ := one hr hq hx
    obtain ⟨T,ht,hc⟩ := ih (fun j hj => hu _ (Finset.mem_insert_of_mem hj))
    obtain ⟨hf,he⟩ := hz.join ht (by simp [hi])
    exact ⟨{z} ∪ T,by simpa using hf,by rw [he,hc]; simp [hi,add_comm]⟩

#print axioms all_coords

/-- Each symbol names a coordinate. Under a permutation of the symbols
the test indexed by (j,k) reads the k-th bit of the owner of symbol j. -/
theorem permutation_group (hr : Rich E g) (hq : 2 ≤ q)
    (B : Finset I) {x : X} (hB : B ⊆ E x) (hc : B.card ≤ q) :
    ∃ W, Forces g B W ∧ B.card * width B.card ≤ 3*B.card + 12*W.card := by
  let L := width B.card
  let a : ↥B ↪ Fin q := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hc))
  have hL : Fintype.card ↥B ≤ Fintype.card (Fin L → Bool) := by
    simpa [Fintype.card_fun,L] using width_le B.card
  let code : ↥B ↪ (Fin L → Bool) :=
    ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hL)).trans
      (Fintype.equivFin _).symm.toEmbedding
  let p (r : ↥B × Fin L) (i : I) :=
    if h : i ∈ B then if code ⟨i,h⟩ r.2 then some (a r.1) else none else none
  have hp (r) (i) (hi : p r i ≠ none) : i ∈ E x := by
    by_cases h : i ∈ B
    · exact hB h
    simp [p,h] at hi
  choose z c hz using fun r => hr x (p r) (hp r)
  let v (e : Equiv.Perm ↥B) (i : I) : Fin q :=
    if h : i ∈ B then a (e ⟨i,h⟩) else ⟨0,by omega⟩
  have read (e : Equiv.Perm ↥B) (w : I → Fin q) (hw : ∀ i ∈ B, w i = v e i)
      (r : ↥B × Fin L) : g w (z r) ≠ c r ↔ code (e.symm r.1) r.2 = true := by
    have hit (i) : Hit (p r) w i ↔
        i = (e.symm r.1).val ∧ code (e.symm r.1) r.2 = true := by
      by_cases h : i ∈ B
      · rw [Hit,hw i h]
        simp only [p,v,dite_eq_left h]
        let u : ↥B := ⟨i,h⟩
        by_cases eq : u = e.symm r.1
        · have ei : e u = r.1 := by rw [eq,Equiv.apply_symm_apply]
          change (if code u _ then _ else _) = some (a (e u)) ↔
            u.val = _ ∧ _
          rw [ei,eq]
          simp
        have ne : i ≠ (e.symm r.1).val := fun h => eq (Subtype.ext h)
        have ne' : r.1 ≠ e u := by
          intro he
          apply eq
          rw [he,Equiv.symm_apply_apply]
        have ne'' : a r.1 ≠ a (e ⟨i,h⟩) := fun he => ne' (a.injective he)
        split <;> simp [ne,ne'']
      have ne : i ≠ (e.symm r.1).val := fun he => h (he.symm ▸ (e.symm r.1).property)
      simp [Hit,p,h,ne]
    rw [hz r w (fun i j h1 h2 => ((hit i).mp h1).1.trans ((hit j).mp h2).1.symm)]
    simp only [hit,exists_eq_left]
  let T := Finset.univ.image z
  let tr (e : Equiv.Perm ↥B) := T.filter fun x => g (v e) x = true
  have mem (e : Equiv.Perm ↥B) (r) : z r ∈ tr e ↔ g (v e) (z r) = true :=
    (Finset.mem_filter.trans (and_iff_right (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)))
  have inj : Function.Injective tr := by
    intro e f he
    have h : e.symm = f.symm := by
      ext j
      apply congrArg Subtype.val
      apply code.injective
      funext k
      let r := (j,k)
      have eq : g (v e) (z r) = g (v f) (z r) :=
        Bool.eq_iff_iff.mpr (by rw [← mem,← mem,he])
      exact Bool.eq_iff_iff.mpr (by
        rw [← read e (v e) (fun _ _ => rfl) r,← read f (v f) (fun _ _ => rfl) r,eq])
    exact congrArg Equiv.symm h
  let A := Finset.univ.image tr
  have sub : ∀ S ∈ A, S ⊆ T := by
    intro S hs
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.filter_subset _ _
  have ht : T.card ≤ B.card * width B.card :=
    Finset.card_image_le.trans (by simp [Fintype.card_prod,L])
  have ha : B.card.factorial ≤ A.card := by
    unfold A
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,
      Fintype.card_perm,Fintype.card_coe]
  obtain ⟨W,hW,hcost⟩ := large_trace sub ht ha
  obtain ⟨Y,hy,hwy⟩ := hW.exists_superset
  have hwt : W ⊆ T := hwy.trans (sub _ hy)
  refine ⟨W,fun b => ?_,hcost⟩
  obtain ⟨F,hF,hf⟩ := hW (Finset.filter_subset (fun x => b x = true) W)
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hF
  refine ⟨v e,fun w hw x hx => ?_⟩
  obtain ⟨r,_,hr'⟩ := Finset.mem_image.mp (hwt hx)
  subst x
  have eq : g w (z r) = g (v e) (z r) :=
    unique_bool ((read e w hw r).trans (read e (v e) (fun _ _ => rfl) r).symm)
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  have hh := Finset.ext_iff.mp hf (z r)
  simpa [hx,mem] using hh

#print axioms permutation_group

end SampleCompression.SeedResearch.Probe
