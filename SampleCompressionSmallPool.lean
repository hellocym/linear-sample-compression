import SampleCompressionVCOneWeakTrace

/-! Exact small-pool characterization for SC06-E. With at most four
candidates, the weak law is equivalent to an exact fitting row or four
rows with pairwise disjoint error sets. In particular a one-point trace
key is equivalent to containing an exact fitting representative. -/
namespace SampleCompression.SeedResearch
universe u
variable {X : Type u}

/-- Characterization eliminates continuous weights entirely for pools of
size at most four. The statement allows zero-sized pools and samples. -/
theorem weakLaw_small_pool_iff {C : Finset (X → Bool)} {S : Sample X}
    (hc : C.card ≤ 4) :
    WeakLaw C S ↔
      (∃ g ∈ C, Fits g S) ∨
      (C.card = 4 ∧ ∀ p ∈ S, (C.filter (fun g => g p.1 ≠ p.2)).card ≤ 1) := by
  classical
  constructor
  · intro h
    by_cases hfit : ∃ g ∈ C, Fits g S
    · exact Or.inl hfit
    · right
      obtain ⟨w,hw,hwp⟩ := h
      let W := ∑ g ∈ C, w g
      have hW : 0 < W := hw
      have badBound (p : X × Bool) (hp : p ∈ S) :
          4*(∑ g ∈ C.filter (fun g => g p.1 ≠ p.2), w g) ≤ W := by
        have hs : (∑ g ∈ C.filter (fun g => g p.1 = p.2), w g) +
            (∑ g ∈ C.filter (fun g => g p.1 ≠ p.2), w g) = W :=
          Finset.sum_filter_add_sum_filter_not C (fun g => g p.1 = p.2) w
        have hh : 3*W ≤ 4*(∑ g ∈ C.filter (fun g => g p.1 = p.2), w g) := hwp p hp
        omega
      have hrow (g : X → Bool) (hg : g ∈ C) : 4*w g ≤ W := by
        have hnot : ¬ Fits g S := fun h => hfit ⟨g,hg,h⟩
        simp only [Fits,not_forall] at hnot
        obtain ⟨x,y,hp,hbad⟩ := hnot
        have hm : g ∈ C.filter (fun a => a x ≠ y) := Finset.mem_filter.mpr ⟨hg,hbad⟩
        have hs : w g ≤ ∑ a ∈ C.filter (fun a => a x ≠ y), w a :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
        exact (Nat.mul_le_mul_left 4 hs).trans (badBound (x,y) hp)
      have hsum : 4*W ≤ C.card*W := by
        calc
          4*W = ∑ g ∈ C, 4*w g := by rw [Finset.mul_sum]
          _ ≤ ∑ _g ∈ C, W := Finset.sum_le_sum hrow
          _ = _ := by simp
      have hcard : C.card = 4 := by
        have hle : 4 ≤ C.card := Nat.le_of_mul_le_mul_right hsum hW
        omega
      have hEqual (g : X → Bool) (hg : g ∈ C) : 4*w g = W := by
        by_contra hn
        have hlt : 4*w g < W := lt_of_le_of_ne (hrow g hg) hn
        have hs : (∑ g ∈ C, 4*w g) < ∑ _g ∈ C, W :=
          Finset.sum_lt_sum hrow ⟨g,hg,hlt⟩
        rw [← Finset.mul_sum] at hs
        have he : (∑ _g ∈ C, W) = 4*W := by simp [hcard]
        rw [he] at hs
        exact (lt_irrefl _ hs)
      refine ⟨hcard,?_⟩
      intro p hp
      let B := C.filter (fun g => g p.1 ≠ p.2)
      have hs : B.card*W ≤ W := calc
        B.card*W = ∑ _g ∈ B, W := by simp
        _ = ∑ g ∈ B, 4*w g := by
          apply Finset.sum_congr rfl
          intro g hg
          exact (hEqual g (Finset.mem_filter.mp hg).1).symm
        _ = 4*(∑ g ∈ B,w g) := by rw [Finset.mul_sum]
        _ ≤ W := badBound p hp
      exact Nat.le_of_mul_le_mul_right (by simpa using hs) hW
  · intro h
    rcases h with ⟨g,hg,hfit⟩ | ⟨hcard,hbad⟩
    · exact weakLaw_of_fitting_row hg hfit
    · have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      apply weakLaw_of_subpool (P := C) Finset.Subset.rfl hne
      intro p hp
      have hs : (C.filter (fun g => g p.1 = p.2)).card+
          (C.filter (fun g => g p.1 ≠ p.2)).card = C.card :=
        Finset.card_filter_add_card_filter_not (s := C) (fun g => g p.1 = p.2)
      have hb := hbad p hp
      omega

theorem weakLaw_two_pool_iff {C : Finset (X → Bool)} {S : Sample X}
    (hc : C.card ≤ 2) : WeakLaw C S ↔ ∃ g ∈ C, Fits g S := by
  rw [weakLaw_small_pool_iff (hc.trans (by decide))]
  constructor
  · rintro (h | ⟨hc4,_⟩)
    · exact h
    · omega
  · exact Or.inl

theorem singleton_key_weak_iff {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} (hpool : IsTraceSystem H pool)
    {K S : Sample X} (hK : K.card ≤ 1) :
    WeakLaw (pool K) S ↔ ∃ g ∈ pool K, Fits g S := by
  apply weakLaw_two_pool_iff
  exact (trace_system_card hpool K).trans ((Nat.pow_le_pow_right (by decide) hK).trans_eq (by decide))

theorem two_key_weak_iff {H : Set (X → Bool)}
    {pool : Sample X → Finset (X → Bool)} (hpool : IsTraceSystem H pool)
    {K S : Sample X} (hK : K.card ≤ 2) :
    WeakLaw (pool K) S ↔
      (∃ g ∈ pool K, Fits g S) ∨
      ((pool K).card = 4 ∧ ∀ p ∈ S, ((pool K).filter (fun g => g p.1 ≠ p.2)).card ≤ 1) := by
  apply weakLaw_small_pool_iff
  exact (trace_system_card hpool K).trans ((Nat.pow_le_pow_right (by decide) hK).trans_eq (by decide))

#print axioms weakLaw_small_pool_iff
#print axioms singleton_key_weak_iff
#print axioms two_key_weak_iff
end SampleCompression.SeedResearch

