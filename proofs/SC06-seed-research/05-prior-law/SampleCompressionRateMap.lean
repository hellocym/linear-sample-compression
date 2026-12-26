import SampleCompressionRateSum

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Ordinary compression passes to a domain with duplicate columns
and back. This also applies to unconstrained codes on many copies. -/
variable {X Y : Type} {H : Set (X → Bool)} {G : Set (Y → Bool)} {k n : ℕ}

lemma fits_project {g : Y → Bool} {f : X → Y} {S : Sample X} :
    Fits g (projectSample f S) ↔ Fits (g ∘ f) S := by
  constructor
  · intro h x b hb
    exact h _ b (Finset.mem_image.mpr ⟨(x,b),hb,rfl⟩)
  · intro h y b hb
    obtain ⟨⟨x,c⟩,hc,e⟩ := Finset.mem_image.mp hb
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h x c hc

lemma pull (h : Compressible G k) (f : X → Y)
    (ok : ∀ g ∈ H, ∃ d ∈ G, g = d ∘ f) : Compressible H k := by
  obtain ⟨e,d,bound⟩ := h
  let dec := fun U => d (projectSample f U) ∘ f
  have pick (S : Sample X) (hs : Realizable H S) :
      ∃ U : Sample X, U ⊆ S ∧ U.card ≤ k ∧ Fits (dec U) S := by
    obtain ⟨g,hg,hf⟩ := hs
    obtain ⟨a,ha,rfl⟩ := ok g hg
    obtain ⟨sub,c,hit⟩ := bound (projectSample f S) ⟨a,ha,fits_project.mpr hf⟩
    obtain ⟨U,hu,le,eq⟩ := lift_projected_key f S _ sub
    exact ⟨U,hu,le.trans c,by unfold dec; rw [eq]; exact fits_project.mp hit⟩
  refine ⟨fun S => if hr : Realizable H S then (pick S hr).choose else ∅,dec,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using (pick S hs).choose_spec

theorem columns (h : Compressible (ColumnClass H) k) : Compressible H k := by
  apply pull h (columnMap H)
  intro g hg
  exact show g ∈ PullbackClass (ColumnClass H) (columnMap H) from by
    rwa [column_pullback_eq H]

theorem copies_columns (h : Compressible (Copies H n) k) :
    Compressible (Copies (ColumnClass H) n) k := by
  choose select back using columnMap_surj H
  apply pull h (fun p => (p.1, select p.2))
  intro g hg
  refine ⟨fun p => g (p.1,columnMap H p.2),fun i => hg i,?_⟩
  funext ⟨i,y⟩
  exact congrArg (fun z => g (i,z)) (back y).symm

theorem column_bound [Fintype (ColumnDomain H)] {b a r : ℕ} (hn : 0 < n)
    (hc : Compressible (Copies H n) a) (small : a ≤ r*n)
    (hx : Fintype.card (ColumnDomain H) ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(6*r+b+10)) :=
  columns (from_power hn (copies_columns hc) small hx)

#print axioms column_bound

end
end SampleCompression.SeedResearch.Rate
