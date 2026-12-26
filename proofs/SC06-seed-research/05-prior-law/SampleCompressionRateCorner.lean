import SampleCompressionRateDouble

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

namespace Corner

/-! Faces determined by coordinatewise minima. -/
variable {I V : Type} {r : I → V → ℕ} {s : Finset V} {f : I → V}

def Face (r : I → V → ℕ) (s : Finset V) :=
  ∀ y : V, ∃ i, ∀ x ∈ s, r i y ≤ r i x

def Minima (r : I → V → ℕ) (s : Finset V) (f : I → V) :=
  ∀ i, f i ∈ s ∧ ∀ x ∈ s, r i (f i) ≤ r i x

lemma Face.sub {t : Finset V} (h : Face r s) (ht : t ⊆ s) : Face r t := by
  intro y
  obtain ⟨i,hi⟩ := h y
  exact ⟨i,fun x hx => hi x (ht hx)⟩

lemma minima_exists (r : I → V → ℕ) (hs : s.Nonempty) :
    ∃ f, Minima r s f := by
  choose f h1 h2 using fun i => Finset.exists_min_image s (r i) hs
  exact ⟨f,fun i => ⟨h1 i,h2 i⟩⟩

lemma Minima.onto [Fintype I] (h : Minima r s f) (inj : ∀ i, Function.Injective (r i))
    (face : Face r s) : Finset.univ.image f = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (h i).1
  · intro hx
    obtain ⟨i,hi⟩ := face x
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,inj i
      (le_antisymm ((h i).2 x hx) (hi _ (h i).1))⟩

lemma Minima.unique [Fintype I] (h : Minima r s f) (inj : ∀ i, Function.Injective (r i))
    (face : Face r s) (card : s.card = Fintype.card I) : Function.Injective f := by
  have hi : Set.InjOn f (↑(Finset.univ : Finset I)) := Finset.card_image_iff.mp
    (by rw [h.onto inj face,card,Finset.card_univ])
  exact fun _ _ eq => hi (Finset.mem_univ _) (Finset.mem_univ _) eq

def Opens (r : I → V → ℕ) (s : Finset V) (i : I) (y : V) :=
  ∀ j, j ≠ i → ∃ x ∈ s, r j x < r j y

lemma Opens.only {y : V} {i j : I} (hi : Opens r s i y) (hj : Opens r s j y)
    (face : Face r s) : i = j := by
  obtain ⟨a,ha⟩ := face y
  have aux {k : I} (op : Opens r s k y) : a = k := by
    by_contra bad
    obtain ⟨x,hx,lt⟩ := op a bad
    exact lt.not_ge (ha x hx)
  exact (aux hi).symm.trans (aux hj)

lemma Opens.below {y : V} {i : I} (hi : Opens r s i y)
    (face : Face r s) (x : V) (hx : x ∈ s) : r i y ≤ r i x := by
  obtain ⟨j,hj⟩ := face y
  by_cases e : j = i
  · subst j; exact hj x hx
  obtain ⟨v,hv,lt⟩ := hi j e
  exact False.elim (lt.not_ge (hj v hv))

#print axioms Minima.onto

end Corner

end
end SampleCompression.SeedResearch.Rate
