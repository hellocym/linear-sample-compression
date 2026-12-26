import SampleCompressionExchangePentagon

/-! The pair can be oriented uniquely by walking one or two
steps clockwise. Decode it using eight cyclic representatives. -/
namespace SampleCompression.SeedResearch.Exchange.Pentagon
open scoped Classical

abbrev Code := Point × Bool × Bool × Bool

def dest (x : Point) (d : Bool) := x + if d then 2 else 1

def message (u : Code) : Sample Point :=
  {(u.1,u.2.2.1),(dest u.1 u.2.1,u.2.2.2)}

def base : Bool → Bool → Bool → ℕ
  | false,false,false => 12
  | false,false,true => 6
  | false,true,false => 13
  | false,true,true => 3
  | true,false,false => 24
  | true,false,true => 6
  | true,true,false => 17
  | true,true,true => 13

def readPair (u : Code) (x : Point) :=
  Nat.testBit (base u.2.1 u.2.2.1 u.2.2.2) (x-u.1).val

def selectPair (i : Fin 10) (x : Point) (d : Bool) : Code :=
  (x,d,row i x,row i (dest x d))

set_option maxHeartbeats 1800000 in
lemma unique_pair : ∀ u v, message u = message v → u = v := by decide +kernel

set_option maxHeartbeats 1800000 in
lemma table : ∀ (i : Fin 10) (D : Finset Point), 2 ≤ D.card →
    ∃ x ∈ D, ∃ d, dest x d ∈ D ∧ ∀ y ∈ D, readPair (selectPair i x d) y = row i y := by
  decide +kernel

noncomputable def read (T : Sample Point) : Point → Bool :=
  if h : ∃ u, message u = T then readPair h.choose
  else fun x => decide ((x,true) ∈ T)

lemma read_eq (u : Code) : read (message u) = readPair u := by
  have h : ∃ v, message v = message u := ⟨u,rfl⟩
  simp only [read,dite_eq_left h,unique_pair _ _ h.choose_spec]

lemma read_short {S : Sample Point} {f : Point → Bool} (fit : Fits f S) (hs : S.card < 2) :
    Fits (read S) S := by
  have small : ∀ u, (message u).card = 2 := by decide +kernel
  have ne : ¬ ∃ u, message u = S := by
    rintro ⟨u,rfl⟩
    rw [small] at hs
    omega
  intro x b hx
  simp only [read,dite_eq_right ne]
  cases b
  · exact decide_eq_false (fun h => Bool.false_ne_true
      ((fit _ _ hx).symm.trans (fit _ _ h)))
  exact decide_eq_true hx

lemma dom_mem {X : Type} {S : Sample X} {x : X} : x ∈ dom S ↔ ∃ c, (x,c) ∈ S := by
  simp [dom]

lemma read_long {S : Sample Point} {i : Fin 10} (fit : Fits (row i) S) (hs : 2 ≤ S.card) :
    ∃ T ⊆ S, T.card ≤ 2 ∧ Fits (read T) S := by
  have h : Realizable pent S := ⟨_,Set.mem_range_self i,fit⟩
  obtain ⟨x,hx,d,hd,eq⟩ := table i (dom S) (by rwa [dom_card h])
  have mem (y) (hy : y ∈ dom S) : (y,row i y) ∈ S := by
    obtain ⟨b,hb⟩ := dom_mem.mp hy
    rwa [fit _ _ hb]
  refine ⟨message (selectPair i x d),Finset.insert_subset (mem _ hx)
    (Finset.singleton_subset_iff.mpr (mem _ hd)),Finset.card_le_two,?_⟩
  rw [read_eq]
  intro y c hy
  have yd : y ∈ dom S := dom_mem.mpr ⟨c,hy⟩
  exact (eq y yd).trans (fit y c hy)

theorem two : Compressible pent 2 := by
  have pick (S : Sample Point) (h : Realizable pent S) :
      ∃ T ⊆ S, T.card ≤ 2 ∧ Fits (read T) S := by
    obtain ⟨_,⟨i,rfl⟩,fit⟩ := h
    rcases lt_or_ge S.card 2 with lt|ge
    · exact ⟨S,Finset.Subset.rfl,lt.le,read_short fit lt⟩
    exact read_long fit ge
  refine ⟨fun S => if h : Realizable pent S then (pick S h).choose else ∅,read,?_⟩
  intro S h
  simpa only [dite_eq_left h] using (pick S h).choose_spec

#print axioms table
#print axioms two

end SampleCompression.SeedResearch.Exchange.Pentagon
