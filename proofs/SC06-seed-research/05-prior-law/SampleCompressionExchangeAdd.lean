import SampleCompressionExchangeFaces

/-! The least budget for the fixed-priority scheme is exactly
additive under independent products of nonempty classes. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

lemma Core.onLeft (h : Core H k F) (ne : J.Nonempty) :
    ∃ R, Core (ProductClass H J) k R := by
  obtain ⟨g,hg⟩ := ne
  have empty : Realizable J ∅ := ⟨g,hg,by simp [Fits]⟩
  let D (U : Sample X) := mergeSamples U (∅ : Sample Y)
  refine ⟨F.image D,h.nonempty.image _,?_,?_⟩
  · intro T ht
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨join_real.mpr ⟨(h.legal _ hu).1,empty⟩,by simp [D,join_card,(h.legal _ hu).2]⟩
  intro T ht
  obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨x,mv⟩ := h.move _ hu
  refine ⟨Sum.inl x,fun b e => mv.1 b (merge_inl.mp e),fun b => ⟨?_,?_⟩⟩
  · simp only [D,join_add_l,join_real]
    exact ⟨(mv.2 b).1,empty⟩
  rintro ⟨y|y,c⟩ he
  · simp only [D,swapIn,join_erase_l,join_add_l]
    exact Finset.mem_image_of_mem D ((mv.2 b).2 _ (merge_inl.mp he))
  exact (Finset.notMem_empty _ (merge_inr.mp he)).elim

lemma Core.onRight (j : Core J l G) (ne : H.Nonempty) :
    ∃ R, Core (ProductClass H J) l R := by
  obtain ⟨g,hg⟩ := ne
  have empty : Realizable H ∅ := ⟨g,hg,by simp [Fits]⟩
  let D (V : Sample Y) := mergeSamples (∅ : Sample X) V
  refine ⟨G.image D,j.nonempty.image _,?_,?_⟩
  · intro T ht
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨join_real.mpr ⟨empty,(j.legal _ hv).1⟩,by simp [D,join_card,(j.legal _ hv).2]⟩
  intro T ht
  obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨y,mv⟩ := j.move _ hv
  refine ⟨Sum.inr y,fun b e => mv.1 b (merge_inr.mp e),fun b => ⟨?_,?_⟩⟩
  · simp only [D,join_add_r,join_real]
    exact ⟨empty,(mv.2 b).1⟩
  rintro ⟨x|x,c⟩ he
  · exact (Finset.notMem_empty _ (merge_inl.mp he)).elim
  simp only [D,swapIn,join_erase_r,join_add_r]
  exact Finset.mem_image_of_mem D ((mv.2 b).2 _ (merge_inr.mp he))

variable [Fintype X] [Fintype Y]

lemma Core.lt_size (h : Core H k F) : k < prioritySize H :=
  lt_of_not_ge (fun e => (size_clear H).mono e _ h)

theorem priority_add (hn : H.Nonempty) (jn : J.Nonempty) :
    prioritySize (ProductClass H J) = prioritySize H + prioritySize J := by
  apply Nat.le_antisymm (size_le ((size_clear H).product (size_clear J)))
  by_cases hl : prioritySize H = 0
  · rw [hl,zero_add]
    by_contra! lt
    obtain ⟨G,hg⟩ := below_size lt
    obtain ⟨R,hr⟩ := hg.onRight hn
    exact (lt_irrefl _ hr.lt_size)
  by_cases hr : prioritySize J = 0
  · rw [hr,add_zero]
    by_contra! lt
    obtain ⟨F,hf⟩ := below_size lt
    obtain ⟨R,hm⟩ := hf.onLeft jn
    exact (lt_irrefl _ hm.lt_size)
  obtain ⟨F,hf⟩ := below_size (show prioritySize H - 1 < prioritySize H by omega)
  obtain ⟨G,hg⟩ := below_size (show prioritySize J - 1 < prioritySize J by omega)
  obtain ⟨R,mv⟩ := hf.product hg
  have h := mv.lt_size
  omega

theorem copies (hn : H.Nonempty) (hd : VCAtMost H k) {n : ℕ} (pos : 0 < n) :
    ∃ (Y : Type) (_inst : Fintype Y) (J : Set (Y → Bool)), J.Nonempty ∧
      VCAtMost J (n*k) ∧ prioritySize J = n*prioritySize H := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n; exact ⟨X,inferInstance,H,hn,by simpa,by simp⟩
    obtain ⟨Z,inst,K,kn,kv,eq⟩ := ih (by omega)
    let _ := inst
    refine ⟨Z ⊕ X,inferInstance,ProductClass K H,?_,?_,?_⟩
    · obtain ⟨g,hg⟩ := kn
      obtain ⟨f,hf⟩ := hn
      exact ⟨_,g,hg,f,hf,rfl⟩
    · rw [Nat.succ_mul]; exact product_vcAtMost kv hd
    rw [priority_add kn hn,eq,Nat.succ_mul]

theorem remove_constant {a c : ℕ}
    (bound : ∀ (Y : Type) [Fintype Y] (J : Set (Y → Bool)) (d : ℕ),
      J.Nonempty → VCAtMost J d → prioritySize J ≤ a*d+c)
    (hn : H.Nonempty) (hd : VCAtMost H k) : prioritySize H ≤ a*k := by
  obtain ⟨Z,inst,K,kn,kv,eq⟩ := copies hn hd (Nat.succ_pos c)
  let _ := inst
  have le := bound Z K _ kn kv
  rw [eq,mul_left_comm a (c+1)] at le
  by_contra! lt
  have low := Nat.mul_le_mul_left (c+1) lt
  rw [Nat.mul_succ] at low
  change (c+1)*prioritySize H ≤ (c+1)*(a*k)+c at le
  omega

#print axioms priority_add
#print axioms copies
#print axioms remove_constant

end SampleCompression.SeedResearch.Exchange
