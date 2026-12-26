import SampleCompressionExchangeFiber

/-! Arbitrarily large gap between the fixed-priority budget
and ordinary labeled compression. The VC dimension is exact. -/
namespace SampleCompression.SeedResearch.Exchange.Pentagon
open scoped Classical

lemma joined_size {X Y : Type} (A : Finset X) (B : Finset Y) :
    (A.map inlEmbedding ∪ B.map inrEmbedding).card = A.card + B.card := by
  have ds : Disjoint (A.map (inlEmbedding (Y := Y)))
      (B.map (inrEmbedding (X := X))) := by
    apply Finset.disjoint_left.mpr
    intro z hz he
    obtain ⟨a,_,ha'⟩ := Finset.mem_map.mp hz
    obtain ⟨b,_,hb'⟩ := Finset.mem_map.mp he
    have bad : Sum.inl a = (Sum.inr b : X ⊕ Y) := ha'.trans hb'.symm
    contradiction
  rw [Finset.card_union_of_disjoint ds,Finset.card_map,Finset.card_map]

lemma add_pair {X : Type} {H : Set (X → Bool)} {A : Finset X} (ha : Shatters H A) :
    ∃ D, Shatters (ProductClass H pent) D ∧ D.card = A.card + 2 := by
  refine ⟨_,product_shatters ha pair,?_⟩
  exact (joined_size A ({0,1} : Finset Point)).trans (congrArg (A.card + ·) (by decide))

theorem gap_family (n : ℕ) (hn : 0 < n) :
    ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)),
      VCAtMost H (n*2) ∧ (∃ D, Shatters H D ∧ D.card = n*2) ∧
      Compressible H (n*2) ∧ prioritySize H = n*3 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases z : k = 0
    · subst k
      exact ⟨Point,inferInstance,pent,vc,⟨_,pair,by decide⟩,two,exact_priority⟩
    obtain ⟨X,inst,H,hv,⟨A,ha,ac⟩,hc,hp⟩ := ih (by omega)
    let _ := inst
    obtain ⟨D,hd,dc⟩ := add_pair ha
    obtain ⟨f,hf,_⟩ := ha (fun _ => false)
    rw [Nat.succ_mul,Nat.succ_mul]
    refine ⟨X ⊕ Point,inferInstance,ProductClass H pent,product_vcAtMost hv vc,
      ⟨D,hd,by rw [dc,ac]⟩,Block.product_bound hc two,?_⟩
    rw [priority_add ⟨f,hf⟩ (show pent.Nonempty from ⟨row 0,Set.mem_range_self _⟩),
      hp,exact_priority]

theorem no_additive_repair (c : ℕ) :
    ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)) (d : ℕ),
      VCAtMost H d ∧ Compressible H d ∧ ¬ Clear H (d+c) := by
  obtain ⟨X,inst,H,hv,_,hc,hp⟩ := gap_family (c+1) (by omega)
  let _ := inst
  refine ⟨X,inst,H,_,hv,hc,fun good => ?_⟩
  have le := size_le good
  omega

#print axioms gap_family
#print axioms no_additive_repair

end SampleCompression.SeedResearch.Exchange.Pentagon
