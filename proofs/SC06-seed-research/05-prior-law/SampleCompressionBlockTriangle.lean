import SampleCompressionHiddenBlock

/-! A finite product of monochromatic triangles. The bound depends
only on the number of coordinates and on the finite color space. -/
namespace SampleCompression.SeedResearch.HiddenBlock
open scoped Classical
variable {I C : Type}

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : a < b
  bc : b < c

def triangleSize : ℕ → ℕ
  | 0 => 2
  | n+1 => (n+1) * triangleSize n + 1

lemma triangleSize_pos (n) : 0 < triangleSize n := by
  cases n <;> simp [triangleSize]

lemma triangle_sub (n : ℕ) (F : Finset C) (S : Finset ℕ)
    (f : ℕ × ℕ → C) (hf : F.card = n) (hs : triangleSize n ≤ S.card)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → f (x,y) ∈ F) :
    ∃ t : Triple, t.c ∈ S ∧ f (t.a,t.b) = f (t.a,t.c) ∧ f (t.a,t.b) = f (t.b,t.c) := by
  induction n generalizing F S with
  | zero =>
    rw [triangleSize] at hs
    have hp : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hp
    have hx : x ∈ S := S.min'_mem hp
    have hy : (S.erase x).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hx]; omega)
    obtain ⟨y,hy'⟩ := hy
    obtain ⟨hne,hy'⟩ := Finset.mem_erase.mp hy'
    have he := h x hx y hy' ((Finset.min'_le S y hy').lt_of_ne hne.symm)
    rw [Finset.card_eq_zero.mp hf] at he
    exact (Finset.notMem_empty _ he).elim
  | succ n ih =>
    rw [triangleSize] at hs
    have hp : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hp
    have hx : x ∈ S := S.min'_mem hp
    let g (y) := f (x,y)
    have step (y) (hy : y ∈ S.erase x) : y ∈ S ∧ x < y := by
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hy
      exact ⟨hm,(Finset.min'_le S y hm).lt_of_ne hne.symm⟩
    have big : ∃ z ∈ F, triangleSize n ≤ ((S.erase x).filter (fun y => g y = z)).card := by
      by_contra! hn
      have hc : (S.erase x).card ≤ (triangleSize n - 1)*F.card := by
        apply Finset.card_le_mul_card_image_of_maps_to (f := g)
        · exact fun y hy => h x hx y (step y hy).1 (step y hy).2
        intro z hz
        have := hn z hz
        omega
      rw [Finset.card_erase_of_mem hx,hf,mul_comm] at hc
      have hlt := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (triangleSize_pos n)
        (by decide : 0 < 1)) (show 0 < n+1 by omega)
      omega
    obtain ⟨z,hz,hz'⟩ := big
    let T := (S.erase x).filter (fun y => g y = z)
    have mem (y) (hy : y ∈ T) : y ∈ S ∧ x < y ∧ f (x,y) = z := by
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
      exact ⟨(step y hy).1,(step y hy).2,he⟩
    by_cases he : ∃ y ∈ T, ∃ w ∈ T, y < w ∧ f (y,w) = z
    · obtain ⟨y,hy,w,hw,hl,eq⟩ := he
      exact ⟨⟨x,y,w,(mem y hy).2.1,hl⟩,(mem w hw).1,
        (mem y hy).2.2.trans (mem w hw).2.2.symm,(mem y hy).2.2.trans eq.symm⟩
    push Not at he
    obtain ⟨t,ht,h1,h2⟩ := ih (F.erase z) T (by rw [Finset.card_erase_of_mem hz,hf]; rfl)
      hz' (fun y hy w hw hl => Finset.mem_erase.mpr
        ⟨he y hy w hw hl,h y (mem y hy).1 w (mem w hw).1 hl⟩)
    exact ⟨t,(mem _ ht).1,h1,h2⟩

def edge (t : Triple) (v : Fin 3) : ℕ × ℕ :=
  if v = 0 then (t.a,t.b) else if v = 1 then (t.a,t.c) else (t.b,t.c)

lemma triangle [Fintype C] (f : ℕ × ℕ → C) :
    ∃ t : Triple, t.c < triangleSize (Fintype.card C) ∧
      ∀ v, f (edge t v) = f (edge t 0) := by
  obtain ⟨t,ht,h1,h2⟩ := triangle_sub (Fintype.card C) Finset.univ
    (Finset.range (triangleSize (Fintype.card C))) f Finset.card_univ
    (by rw [Finset.card_range]) (fun _ _ _ _ _ => Finset.mem_univ _)
  refine ⟨t,Finset.mem_range.mp ht,fun v => ?_⟩
  simp only [edge,ite_true]
  split
  · rfl
  split
  · exact h1.symm
  exact h2.symm

lemma edge_lt (t : Triple) (v : Fin 3) {n : ℕ} (h : t.c < n) :
    (edge t v).1 < n ∧ (edge t v).2 < n := by
  have := t.ab
  have := t.bc
  unfold edge
  split
  · exact ⟨by omega,by omega⟩
  split <;> exact ⟨by omega,by omega⟩

#print axioms triangle

noncomputable def edges (U : Finset I) (t : I → Triple) (p : I → Fin 3) (i : I) : ℕ × ℕ :=
  if i ∈ U then edge (t i) (p i) else (0,0)

theorem product_aux (U : Finset I) (C : Type) [Fintype C] :
    ∃ n : ℕ, ∀ f : (I → ℕ × ℕ) → C,
      ∃ t : I → Triple, (∀ i ∈ U, (t i).c < n) ∧
        ∀ p q, f (edges U t p) = f (edges U t q) := by
  induction U using Finset.induction_on generalizing C with
  | empty =>
    refine ⟨1,fun f => ⟨fun _ => ⟨0,1,2,by decide,by decide⟩,by simp,?_⟩⟩
    intro p q
    exact congrArg f (funext fun i => by simp [edges])
  | @insert a U ha ih =>
    let m := triangleSize (Fintype.card C)
    obtain ⟨n,hn⟩ := ih (Fin m × Fin m → C)
    refine ⟨max n m,fun f => ?_⟩
    let put (r : I → ℕ × ℕ) (v : ℕ × ℕ) (i : I) := if i = a then v else r i
    let g (r : I → ℕ × ℕ) (v : Fin m × Fin m) := f (put r (v.1.val,v.2.val))
    obtain ⟨t,ht,eq⟩ := hn g
    let z : I → Fin 3 := fun _ => 0
    obtain ⟨u,hu,he⟩ := triangle (fun v => f (put (edges U t z) v))
    let w (i) := if i = a then u else t i
    have step (p) : f (edges (insert a U) w p) = f (put (edges U t z) (edge u 0)) := by
      have hv := edge_lt u (p a) hu
      let v : Fin m × Fin m := (⟨_,hv.1⟩,⟨_,hv.2⟩)
      have hh : edges (insert a U) w p = put (edges U t p) (edge u (p a)) := by
        funext j
        by_cases e : j = a
        · subst j
          simp [edges,put,w]
        simp [edges,put,w,e]
      rw [hh]
      exact (congrFun (eq p z) v).trans (he (p a))
    refine ⟨w,?_,fun p q => (step p).trans (step q).symm⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · simp only [w,ite_true]
      exact lt_of_lt_of_le hu (le_max_right _ _)
    simp only [w,ite_eq_right (show i ≠ a from fun e => ha (e ▸ h))]
    exact lt_of_lt_of_le (ht i h) (le_max_left _ _)

theorem product_triangle (I C : Type) [Fintype I] [Fintype C] :
    ∃ n : ℕ, ∀ f : (I → ℕ × ℕ) → C,
      ∃ t : I → Triple, (∀ i, (t i).c < n) ∧
        ∀ p q : I → Fin 3, f (fun i => edge (t i) (p i)) = f (fun i => edge (t i) (q i)) := by
  obtain ⟨n,hn⟩ := product_aux (Finset.univ : Finset I) C
  refine ⟨n,fun f => ?_⟩
  obtain ⟨t,ht,he⟩ := hn f
  refine ⟨t,fun i => ht i (Finset.mem_univ _),fun p q => ?_⟩
  have hh (r : I → Fin 3) : edges Finset.univ t r = fun i => edge (t i) (r i) := by
    funext i
    simp [edges]
  rw [← hh,← hh]
  exact he p q

#print axioms product_triangle

end SampleCompression.SeedResearch.HiddenBlock
