import SampleCompressionExchangeSum

/-! The least priority budget lies between VC dimension and
the size of the domain. Its upper bound on compression is for
ordinary unordered labeled compression. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

variable [Fintype X]

lemma clear_full (H : Set (X → Bool)) : Clear H (Fintype.card X) := by
  intro F h
  obtain ⟨T,ht⟩ := h.nonempty
  obtain ⟨x,mv⟩ := h.move T ht
  have eq := (dom_card (h.legal _ ht).1).trans (h.legal _ ht).2
  have all : dom T = Finset.univ := Finset.eq_univ_of_card _ eq
  exact fresh_out mv.1 Finset.Subset.rfl (by rw [all]; exact Finset.mem_univ _)

noncomputable def prioritySize (H : Set (X → Bool)) :=
  Nat.find (show ∃ k, Clear H k from ⟨_,clear_full H⟩)

theorem size_clear (H : Set (X → Bool)) : Clear H (prioritySize H) :=
  Nat.find_spec (show ∃ k, Clear H k from ⟨_,clear_full H⟩)

lemma size_le (h : Clear H k) : prioritySize H ≤ k :=
  Nat.find_min' (show ∃ k, Clear H k from ⟨_,clear_full H⟩) h

theorem size_iff : prioritySize H ≤ k ↔ ∃ s, Priority H (layer H k) s := by
  rw [priority_iff]
  exact ⟨(size_clear H).mono,size_le⟩

lemma below_size (lt : k < prioritySize H) : ∃ F, Core H k F := by
  by_contra! bad
  exact lt.not_ge (size_le bad)

theorem size_compress (H : Set (X → Bool)) : Compressible H (prioritySize H) :=
  compress (size_clear H)

lemma shattered_face {D : Finset X} (hd : Shatters H D) (lt : k < D.card) :
    ∃ F, Core H k F := by
  let E := (layer H k).filter (fun U => dom U ⊆ D)
  have mem (T) : T ∈ E ↔ Legal H k T ∧ dom T ⊆ D := by
    rw [Finset.mem_filter,mem_layer]
  obtain ⟨U,hu,uc⟩ := Finset.exists_subset_card_eq lt.le
  obtain ⟨f,hf,_⟩ := hd (fun _ => false)
  let v (x : X) := (x,f x)
  have vi : Function.Injective v := fun _ _ h => congrArg Prod.fst h
  refine ⟨E,?_,fun T ht => ((mem T).mp ht).1,?_⟩
  · refine ⟨U.image v,(mem _).mpr ⟨⟨⟨f,hf,?_⟩,?_⟩,?_⟩⟩
    · intro x b hx
      obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
      exact (congrArg f (Prod.mk.inj he).1).symm.trans (Prod.mk.inj he).2
    · rwa [Finset.card_image_of_injective _ vi]
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hp
    exact hu hy
  intro T ht
  obtain ⟨⟨⟨g,hg,fit⟩,tc⟩,sub⟩ := (mem _).mp ht
  have real : Realizable H T := ⟨g,hg,fit⟩
  have ns : ¬ D ⊆ dom T := by
    intro inc
    have he := Finset.card_le_card inc
    rw [dom_card real,tc] at he
    omega
  obtain ⟨x,hx,out⟩ := Finset.not_subset.mp ns
  have fr : Fresh T x := fun b e => out (Finset.mem_image_of_mem Prod.fst e)
  refine ⟨x,fr,fun b => ?_⟩
  obtain ⟨a,ha,eq⟩ := hd (fun y => if y = x then b else g y)
  have extn : Realizable H (insert (x,b) T) := by
    refine ⟨a,ha,fun y c e => ?_⟩
    rcases Finset.mem_insert.mp e with ne|ne
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ne
      simpa using eq _ hx
    have yd : y ∈ dom T := Finset.mem_image_of_mem Prod.fst ne
    have xn : y ≠ x := fun e => out (e ▸ yd)
    exact (eq _ (sub yd)).trans (by simpa only [ite_eq_right xn] using fit _ _ ne)
  refine ⟨extn,fun p hp => (mem _).mpr ⟨⟨below extn
    (Finset.insert_subset_insert _ (Finset.erase_subset _ _)),(swap_card fr b hp).trans tc⟩,?_⟩⟩
  intro y hy
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  rcases Finset.mem_insert.mp hq with e|e
  · subst q; exact hx
  exact sub (Finset.mem_image_of_mem Prod.fst (Finset.mem_of_mem_erase e))

theorem size_vc (H : Set (X → Bool)) : VCAtMost H (prioritySize H) := by
  intro D hd
  by_contra! lt
  obtain ⟨F,h⟩ := shattered_face hd lt
  exact size_clear H F h

#print axioms size_iff
#print axioms size_vc
#print axioms size_compress

end SampleCompression.SeedResearch.Exchange
