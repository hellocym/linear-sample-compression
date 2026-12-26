import SampleCompressionExchangeAlternative

/-! A recursive necessary condition for failure. At each node a single
new input must split the center and every one-point neighbor.
Both restrictions must contain the next level. -/
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {H J : Set (X → Bool)} {D : Finset X} {x : X}
variable {k d t : ℕ} {F : Finset (Sample X)} {V A B : Sample X}

open Compactness

def Fork (H : Set (X → Bool)) (n : ℕ) (P : Set (X → Bool) → Prop) :=
  ∃ U : Finset X, U.card = n ∧ ∃ z ∉ U, HasStar (either H U z) U ∧
    ∀ b : Bool, P (version H {(z,b)})

def ForkTree : ℕ → Set (X → Bool) → Prop
  | 0, H => Fork H 0 (fun _ => True)
  | n+1, H => Fork H (n+1) (ForkTree n)

lemma version_core [Fintype X] (h : Core H k F) (hv : V ∈ F) (hb : B ⊆ V) :
    Core (version H B) (k-B.card) (residual F B) := by
  let G := H.toFinset
  have eq : (↑G : Set (X → Bool)) = H := Set.coe_toFinset _
  have he : version H B = (↑(stay G B) : Set (X → Bool)) := by
    ext g
    simp [version,stay,G]
  rw [he]
  rw [← eq] at h
  exact reply_core h hv hb (full_replies h)

theorem Core.forks [Fintype X] (h : Core H k F) : ForkTree k H := by
  induction k generalizing H F with
  | zero =>
    obtain ⟨V,hv,hm⟩ := Finset.exists_min_image F
      (fun T => (version H T).toFinset.card) h.nonempty
    obtain ⟨z,mv⟩ := h.move _ hv
    have ec := (dom_card (h.legal _ hv).1).trans (h.legal _ hv).2
    exact ⟨dom V,ec,z,fresh_out mv.1 Finset.Subset.rfl,star_of_min mv hm,fun _ => trivial⟩
  | succ k ih =>
    obtain ⟨V,hv,hm⟩ := Finset.exists_min_image F
      (fun T => (version H T).toFinset.card) h.nonempty
    obtain ⟨z,mv⟩ := h.move _ hv
    have ec := (dom_card (h.legal _ hv).1).trans (h.legal _ hv).2
    refine ⟨dom V,ec,z,fresh_out mv.1 Finset.Subset.rfl,star_of_min mv hm,fun b => ?_⟩
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < V.card by rw [(h.legal _ hv).2]; omega)
    have hb : {(z,b)} ⊆ swapIn V p z b :=
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    have child := version_core h ((mv.2 b).2 p hp) hb
    rw [Finset.card_singleton,Nat.add_sub_cancel] at child
    exact ih child

lemma Fork.lift {Y : Finset X} {P : Set (↥Y → Bool) → Prop}
    {Q : Set (X → Bool) → Prop} (hf : Fork (Restrict H Y) k P)
    (ih : ∀ J, P (Restrict J Y) → Q J) : Fork H k Q := by
  obtain ⟨U,hc,z,hz,star,child⟩ := hf
  refine ⟨U.map (up Y),by rwa [Finset.card_map],up Y z,
    by simpa only [Finset.mem_map'] using hz,star_lift star,fun b => ih _ ?_⟩
  have hh := child b
  rw [version_map,Finset.map_singleton] at hh
  exact hh

lemma ForkTree.lift {Y : Finset X} (hf : ForkTree k (Restrict H Y)) : ForkTree k H := by
  induction k generalizing H with
  | zero => exact Fork.lift hf (fun _ _ => trivial)
  | succ k ih => exact Fork.lift hf (fun _ h => ih h)

theorem forks_of_failure (h : ¬ Compressible H k) : ForkTree k H := by
  obtain ⟨Y,F,hf,_⟩ := witness h
  exact hf.forks.lift

theorem fork_bound (h : ¬ ForkTree k H) : Compressible H k :=
  Classical.byContradiction (fun hn => h (forks_of_failure hn))

lemma star_pair {U : Finset X} {z y : X} (hs : HasStar (either H U z) U)
    (hy : y ∈ U) : Shatters H (insert z {y}) := by
  apply lift_split (Finset.singleton_subset_iff.mpr hy)
  obtain ⟨g,hg,ex⟩ := hs
  obtain ⟨f,hf,ne,_⟩ := ex _ hy
  intro b
  by_cases h : g y = b y
  · exact ⟨g,hg,by simpa using h⟩
  have eq : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
  exact ⟨f,hf,by simpa using eq _ _ _ ne h⟩

theorem one_point (hd : VCAtMost H 1) : Compressible H 1 := by
  apply fork_bound
  rintro ⟨U,hc,z,hz,hs,_⟩
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have ne : z ∉ ({y} : Finset X) := fun e => hz (Finset.singleton_subset_iff.mpr hy e)
  have bad := hd _ (star_pair hs hy)
  rw [Finset.card_insert_of_notMem ne,Finset.card_singleton] at bad
  omega

#print axioms forks_of_failure
#print axioms fork_bound
#print axioms one_point

end SampleCompression.SeedResearch.Exchange
