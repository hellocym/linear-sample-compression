import SampleCompressionTreeCover

/-! Product thresholds force at least d seed points, even with an
arbitrarily large residual tree budget independent of the domain size. -/
namespace SampleCompression.SeedResearch.ThresholdProduct
open scoped Classical
variable {d N m r : ℕ}

def row (v : Fin d → Fin N) (x : Fin d × Fin N) : Bool := decide (x.2 < v x.1)

def family (d N : ℕ) : Set (Fin d × Fin N → Bool) := Set.range row

def graph (v : Fin d → Fin N) : Sample (Fin d × Fin N) :=
  Finset.univ.image fun x => (x,row v x)

lemma mem_graph {v : Fin d → Fin N} {x : Fin d × Fin N} {b : Bool} :
    (x,b) ∈ graph v ↔ row v x = b := by simp [graph]

theorem vc (d N : ℕ) : VCAtMost (family d N) d := by
  intro A hA
  have ord : ∀ i j k, (i,j) ∈ A → (i,k) ∈ A → j ≤ k := by
    intro i j k hj hk
    by_contra! hn
    obtain ⟨_,⟨v,rfl⟩,hf⟩ := hA (fun x => decide (x.2 = j))
    have h1 := hf (i,j) hj
    have h2 := hf (i,k) hk
    simp [row,hn.ne] at h1 h2
    exact (not_lt_of_ge h2) (hn.trans h1)
  have hi : Set.InjOn Prod.fst (↑A : Set (Fin d × Fin N)) := by
    rintro ⟨i,j⟩ hj ⟨l,k⟩ hk he
    change i = l at he
    subst l
    rw [le_antisymm (ord i j k hj hk) (ord i k j hk hj)]
  rw [← Finset.card_image_of_injOn hi]
  simpa using Finset.card_le_univ (A.image Prod.fst)

noncomputable local instance instDom : DecidableEq (Fin d × Fin N) := fun a b => Classical.propDecidable (a = b)

/-- Binary search on any one coordinate inside a shared-key fiber.
Both labels occur at each split, so that coordinate cannot be retained. -/
lemma search {K : Sample (Fin d × Fin N)} {P : Sample (Fin d × Fin N) → Prop}
    (i : Fin d) (h : ℕ) (T : Sample (Fin d × Fin N)) (hc : T.card+h = m+1)
    (v : Fin (2^h) → Fin d → Fin N)
    (ho : StrictMono (fun j => v j i))
    (hk : ∀ j, K ⊆ graph (v j))
    (ht : ∀ j, T ⊆ graph (v j) \ K)
    (hp : ∀ j, ∀ U ⊆ graph (v j) \ K, U.card = m+1 → P U) :
    TestTree P h T := by
  induction h generalizing T with
  | zero =>
    rw [TestTree]
    exact hp ⟨0,by simp⟩ T (ht _) (by omega)
  | succ h ih =>
    have size : 2^(h+1) = 2^h + 2^h := by rw [pow_succ]; omega
    have pos : 0 < 2^h := by positivity
    let a : Fin (2^(h+1)) := ⟨2^h-1,by omega⟩
    let x := (i,v a i)
    let L : Fin (2^h) → Fin (2^(h+1)) := fun j => ⟨j.val,by omega⟩
    let R : Fin (2^h) → Fin (2^(h+1)) := fun j => ⟨2^h+j.val,by omega⟩
    have hl (j) : row (v (L j)) x = false := by
      have le : L j ≤ a := by simp only [Fin.le_def,L,a]; omega
      exact decide_eq_false (not_lt_of_ge (ho.monotone le))
    have hr (j) : row (v (R j)) x = true := by
      have lt : a < R j := by simp only [Fin.lt_def,R,a]; omega
      exact decide_eq_true (ho lt)
    let z : Fin (2^h) := ⟨0,pos⟩
    have fresh (b : Bool) : (x,b) ∉ T ∪ K := by
      intro hx
      have eq (j) : row (v j) x = b := mem_graph.mp
        (Finset.union_subset ((ht j).trans Finset.sdiff_subset) (hk j) hx)
      have e := (eq (L z)).trans (eq (R z)).symm
      rw [hl,hr] at e
      contradiction
    have hf (b) : (x,b) ∉ T := fun hx => fresh b (Finset.mem_union_left _ hx)
    have hn (b) : (x,b) ∉ K := fun hx => fresh b (Finset.mem_union_right _ hx)
    rw [TestTree]
    refine ⟨x,hf _,hf _,?_,?_⟩
    · exact ih _ (by rw [Finset.card_insert_of_notMem (hf false)]; omega)
        (fun j => v (L j)) (ho.comp (show StrictMono L from fun _ _ hlt => hlt))
        (fun j => hk _) (fun j => Finset.insert_subset_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨mem_graph.mpr (hl j),hn _⟩,ht _⟩) (fun j => hp (L j))
    · have hR : StrictMono R := by
        intro a b hab
        exact Nat.add_lt_add_left hab _
      exact ih _ (by rw [Finset.card_insert_of_notMem (hf true)]; omega)
        (fun j => v (R j)) (ho.comp hR) (fun j => hk _) (fun j => Finset.insert_subset_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨mem_graph.mpr (hr j),hn _⟩,ht _⟩) (fun j => hp (R j))

lemma fiber_bound (F : Finset (Fin d → Fin N)) {K : Sample (Fin d × Fin N)}
    {P : Sample (Fin d × Fin N) → Prop} (h : ¬ TestTree P (m+1) ∅)
    (hk : ∀ v ∈ F, K ⊆ graph v)
    (hp : ∀ v ∈ F, ∀ U ⊆ graph v \ K, U.card = m+1 → P U) :
    F.card ≤ (2^(m+1)-1)^d := by
  let A (i : Fin d) := F.image fun v => v i
  have bound (i : Fin d) : (A i).card < 2^(m+1) := by
    by_contra! hn
    let e := (A i).orderEmbOfFin rfl
    let t (j : Fin (2^(m+1))) := e (Fin.castLE hn j)
    have hm : StrictMono t := e.strictMono.comp
      (show StrictMono (Fin.castLE hn) from fun _ _ hlt => hlt)
    have hmem (j) : t j ∈ A i := (A i).orderEmbOfFin_mem rfl _
    have hv (j) : ∃ v ∈ F, v i = t j := Finset.mem_image.mp (hmem j)
    choose v hf he using hv
    apply h
    apply search i _ _ (by simp) v _ (fun j => hk _ (hf j))
      (fun _ => Finset.empty_subset _) (fun j => hp _ (hf j))
    simpa only [he] using (show StrictMono t from hm)
  let e (i : Fin d) : ↥(A i) ↪ Fin (2^(m+1)-1) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
      rw [Fintype.card_coe]; have := bound i; omega))
  let f (v : ↥F) (i : Fin d) := e i ⟨v.val i,Finset.mem_image.mpr ⟨_,v.property,rfl⟩⟩
  have hi : Function.Injective f := by
    intro v w hw
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((e i).injective (congrFun hw i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hi

/-- Pad any small key with blanks. -/
lemma small_key_count {α : Type} [Fintype α] (A : Finset (Finset α))
    (h : ∀ K ∈ A, K.card ≤ r) : A.card ≤ (Fintype.card α + 1)^r := by
  let e (K : ↥A) : ↥K.val ↪ Fin r :=
    (Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact h _ K.property))
  let f (K : ↥A) (i : Fin r) : Option α :=
    if hi : ∃ x, e K x = i then some (Classical.choose hi).val else none
  have mem (K : ↥A) (x : α) : x ∈ K.val ↔ ∃ i, f K i = some x := by
    constructor
    · intro hx
      let y : ↥K.val := ⟨x,hx⟩
      have hy : ∃ z, e K z = e K y := ⟨_,rfl⟩
      exact ⟨e K y,by simp only [f,dite_eq_left hy,(e K).injective (Classical.choose_spec hy)]; rfl⟩
    rintro ⟨i,hi⟩
    unfold f at hi
    split at hi
    · rename_i he
      rw [← Option.some.inj hi]
      exact (Classical.choose he).property
    contradiction
  have inj : Function.Injective f := by
    intro K L he
    apply Subtype.ext
    ext x
    rw [mem,mem,he]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

theorem tradeoff (h : TreeCover (family d N) r m) :
    N^d ≤ (2^(m+1)-1)^d * (d*N*2+1)^r := by
  obtain ⟨P,hp,hs⟩ := h
  have hr (v : Fin d → Fin N) : Realizable (family d N) (graph v) :=
    ⟨row v,⟨v,rfl⟩,fun _ _ hx => mem_graph.mp hx⟩
  choose K hk hc ht using fun v => hs _ (hr v)
  let F := (Finset.univ : Finset (Fin d → Fin N))
  have hc' : (F.image K).card ≤ (d*N*2+1)^r := by
    have hb : ∀ k ∈ F.image K, k.card ≤ r := by
      intro k he
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
      exact hc v
    simpa [Fintype.card_prod] using small_key_count _ hb
  have hcount : F.card ≤ (2^(m+1)-1)^d * (F.image K).card := by
    apply Finset.card_le_mul_card_image
    intro k _
    apply fiber_bound (K := k) _ (hp k)
    · intro v hv
      rw [← (Finset.mem_filter.mp hv).2]
      exact hk v
    · intro v hv
      rw [← (Finset.mem_filter.mp hv).2]
      exact ht v
  simpa [F,Fintype.card_fun] using hcount.trans (Nat.mul_le_mul_left _ hc')

/-- For any fixed residual budget m, fewer than d seed points fail
on an explicit finite domain. No prior or decoder assumptions. -/
theorem obstruction (hr : r < d) (m : ℕ) :
    ∃ N : ℕ, VCAtMost (family d N) d ∧ ¬ TreeCover (family d N) r m := by
  let A := (2^(m+1)-1)^d
  let N := A * (d*2+1)^r + 1
  have hn : 0 < N := Nat.succ_pos _
  refine ⟨N,vc d N,?_⟩
  intro h
  have lhs : N*N^r ≤ N^d := by
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right hn hr
  have base : d*N*2+1 ≤ (d*2+1)*N := by nlinarith
  have bad : N*N^r ≤ (A*(d*2+1)^r)*N^r := by
    calc
      _ ≤ N^d := lhs
      _ ≤ A * (d*N*2+1)^r := tradeoff h
      _ ≤ A * ((d*2+1)*N)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
      _ = _ := by rw [mul_pow,mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (show A*(d*2+1)^r < N from Nat.lt_succ_self _)
    (pow_pos hn r)).not_ge bad

#print axioms tradeoff
#print axioms obstruction

theorem side_obstruction (hr : r < d) (b : ℕ) :
    ∃ N : ℕ, VCAtMost (family d N) d ∧
      ¬ SideInformation.SideCompressible (family d N) r b := by
  obtain ⟨N,hvc,h⟩ := obstruction hr b
  exact ⟨N,hvc,fun hs => h (tree_of_side hs)⟩

theorem compression_obstruction (hr : r < d) :
    ∃ N : ℕ, VCAtMost (family d N) d ∧ ¬ Compressible (family d N) r := by
  obtain ⟨N,hvc,h⟩ := side_obstruction hr 0
  exact ⟨N,hvc,fun hs => h (DimensionHalving.side_of_compressible hs)⟩

#print axioms side_obstruction
#print axioms compression_obstruction

/-- Retain the last observed positive from each nonempty block. -/
theorem compress (d N : ℕ) : Compressible (family d N) d := by
  let dec (K : Sample (Fin d × Fin N)) (x : Fin d × Fin N) :=
    decide (∃ j : Fin N, ((x.1,j),true) ∈ K ∧ x.2 ≤ j)
  have pick (S) (hs : Realizable (family d N) S) :
      ∃ K : Sample (Fin d × Fin N), K ⊆ S ∧ K.card ≤ d ∧ Fits (dec K) S := by
    obtain ⟨_,⟨v,rfl⟩,hv⟩ := hs
    let A (i : Fin d) := Finset.univ.filter (fun j : Fin N => ((i,j),true) ∈ S)
    let K := S.filter (fun z => z.2 = true ∧ ∀ j ∈ A z.1.1, j ≤ z.1.2)
    have hi : Set.InjOn (fun z => z.1.1) (↑K : Set ((Fin d × Fin N) × Bool)) := by
      rintro ⟨⟨i,j⟩,b⟩ hx ⟨⟨l,k⟩,c⟩ hy he
      change i = l at he
      subst l
      obtain ⟨hx,hb,hj⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,hc,hk⟩ := Finset.mem_filter.mp hy
      change b = true at hb
      change c = true at hc
      subst b
      subst c
      have eq : j = k := le_antisymm (hk j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
        (hj k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩))
      rw [eq]
    refine ⟨K,Finset.filter_subset _ _,?_,?_⟩
    · rw [← Finset.card_image_of_injOn hi]
      simpa using Finset.card_le_univ (K.image (fun z => z.1.1))
    rintro ⟨i,j⟩ b h
    cases b with
    | false =>
      apply decide_eq_false
      rintro ⟨k,hk,hle⟩
      have h1 := hv (i,j) false h
      have h2 := hv (i,k) true (Finset.mem_filter.mp hk).1
      simp [row] at h1 h2
      exact (not_lt_of_ge h1) (lt_of_le_of_lt hle h2)
    | true =>
      apply decide_eq_true
      have hj : j ∈ A i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      have hn : (A i).Nonempty := ⟨j,hj⟩
      exact ⟨(A i).max' hn,Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hn)).2,rfl,
          fun k hk => Finset.le_max' _ k hk⟩,Finset.le_max' _ _ hj⟩
  refine ⟨fun S => if hs : Realizable (family d N) S then Classical.choose (pick S hs)
    else ∅,dec,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using Classical.choose_spec (pick S hs)

theorem shatter_blocks (d : ℕ) (hn : 2 ≤ N) :
    ∃ A, Shatters (family d N) A ∧ A.card = d := by
  let z : Fin N := ⟨0,by omega⟩
  let o : Fin N := ⟨1,by omega⟩
  let f (i : Fin d) := (i,z)
  refine ⟨Finset.univ.image f,?_,?_⟩
  · intro b
    let v (i) := if b (f i) then o else z
    refine ⟨row v,⟨v,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change decide (z < if b (f i) then o else z) = b (f i)
    cases b (f i) <;> simp [show z < o from Nat.zero_lt_one]
  have hf : Function.Injective f := fun _ _ he => (Prod.mk.inj he).1
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]

#print axioms compress
#print axioms shatter_blocks

end SampleCompression.SeedResearch.ThresholdProduct
