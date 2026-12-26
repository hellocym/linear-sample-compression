import SampleCompressionRateLift

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! From discounted covering to one ordinary unordered labeled message.
A small sample is sent verbatim. Larger samples use the same table,
overwriting the decoder on the observed key. -/
variable {X : Type} [Fintype X] {H : Set (X → Bool)} {r b k : ℕ}

lemma scaled (h : Covered H r) (hk : 6*r+b+10 ≤ k) :
    ∃ q : Sample X → Law X, ∀ S, Realizable H S → 16*k < S.card →
       (S.card:ℝ)*2^(b+4) ≤ score q S k := by
  have pick (m : ℕ) := h (max 16 (m/k)) (le_max_left _ _)
  choose q ok using pick
  refine ⟨mix q,?_⟩
  intro S hs big
  let u := S.card/k
  have kp : 0 < k := by omega
  have hu : 16 ≤ u := (Nat.le_div_iff_mul_le kp).mpr big.le
  have hm : u*k ≤ S.card := Nat.div_mul_le_self _ _
  have hi : S.card+2 ≤ 2*u*k := by
    have h1 : S.card < (u+1)*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
    have h2 := Nat.mul_le_mul_right k hu
    rw [Nat.add_mul,one_mul] at h1
    rw [mul_assoc]
    omega
  have hh := ok S.card S hs
  rw [max_eq_right hu] at hh
  exact (enough hu hk hi).trans (many_hits q hu hm (by omega) (by omega) hh)

def patch (d : Table X) (T : Sample X) (x : X) : Bool :=
  if (x,true) ∈ T then true else if (x,false) ∈ T then false else d T x

omit [Fintype X] in
lemma patched {d : Table X} {S T : Sample X} (sub : T ⊆ S)
    (good : Fits (d T) S) : Fits (patch d T) S := by
  intro x y hy
  have agree (c : Bool) (hc : (x,c) ∈ T) : c = y :=
    (good _ _ (sub hc)).symm.trans (good _ _ hy)
  unfold patch
  split
  · exact agree _ (by assumption)
  split
  · exact agree _ (by assumption)
  exact good _ _ hy

omit [Fintype X] in
lemma verbatim (d : Table X) {S : Sample X} (hs : Realizable H S) :
    Fits (patch d S) S := by
  obtain ⟨g,_,hg⟩ := hs
  intro x b hb
  cases b with
  | true => simp [patch,hb]
  | false =>
    have ne : (x,true) ∉ S := fun h =>
      (show true ≠ false by decide) ((hg _ _ h).symm.trans (hg _ _ hb))
    simp [patch,hb,ne]

theorem one_shot (h : Covered H r) (hn : Fintype.card X ≤ 2^(2^b : ℕ))
    (hk : 6*r+b+10 ≤ k) : Compressible H (16*k) := by
  let B := Finset.univ.filter (fun S : Sample X => Realizable H S ∧ 16*k < S.card)
  obtain ⟨q,ok⟩ := scaled h hk
  obtain ⟨d,good⟩ := round q B hn (k := k) (by simp [B]) (by
    intro S hS
    obtain ⟨_,hs,card⟩ := Finset.mem_filter.mp hS
    exact ok S hs card)
  have pick (S : Sample X) (hs : Realizable H S) :
      ∃ T : Sample X, T ⊆ S ∧ T.card ≤ 16*k ∧ Fits (patch d T) S := by
    by_cases hc : S.card ≤ 16*k
    · exact ⟨S,Finset.Subset.refl _,hc,verbatim d hs⟩
    obtain ⟨T,ht,hit⟩ := good S (Finset.mem_filter.mpr
      ⟨Finset.mem_univ S,hs,lt_of_not_ge hc⟩)
    obtain ⟨sub,cd⟩ := Finset.mem_powersetCard.mp ht
    exact ⟨T,sub,by omega,patched sub hit⟩
  refine ⟨fun S => if e : Realizable H S then (pick S e).choose else ∅,patch d,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using (pick S hs).choose_spec

theorem size_bound (h : Covered H r) (hn : Fintype.card X ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(6*r+b+10)) := one_shot h hn le_rfl

#print axioms one_shot
#print axioms size_bound

end
end SampleCompression.SeedResearch.Rate
