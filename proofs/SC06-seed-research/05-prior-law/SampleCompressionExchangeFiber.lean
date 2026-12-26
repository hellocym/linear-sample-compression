import SampleCompressionExchangeTable

/-! On any four inputs a one-point decoder must use all nine
available messages. This forces all eleven global messages to
decode to distinct members of a ten-row class. -/
namespace SampleCompression.SeedResearch.Exchange.Pentagon
open scoped Classical

abbrev Short := Option (Point × Bool)

def store : Short → Sample Point
  | none => ∅
  | some p => {p}

def menu (i : Point) := Finset.univ.filter (fun u : Short => ∀ p ∈ store u, p.1 ≠ i)

def projection (i : Point) (g : Point → Bool) :=
  (Finset.univ.erase i).filter (fun x => g x = true)

def availableRows (i : Point) := Finset.univ.image (fun j => projection i (row j))

lemma nine : ∀ i, (availableRows i).card = (menu i).card := by decide +kernel

lemma common : ∀ s t : Short, ∃ i : Point, s ∈ menu i ∧ t ∈ menu i := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma forced : ∀ (f : Point → Bool) (s : Short),
    (∀ i, s ∈ menu i → projection i f ∈ availableRows i) →
      ∃ j, ∀ x, f x = row j x := by decide +kernel

lemma short_message {T : Sample Point} (ht : T.card ≤ 1) : ∃ u, store u = T := by
  by_cases emp : T = ∅
  · exact ⟨none,emp.symm⟩
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
  obtain ⟨p,eq⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
  exact ⟨some p,eq.symm⟩

theorem not_one : ¬ Compressible pent 1 := by
  rintro ⟨enc,dec,ok⟩
  let out (u : Short) := dec (store u)
  let view (i : Point) (u : Short) := projection i (out u)
  have cover (i : Point) : availableRows i ⊆ (menu i).image (view i) := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    let S := (Finset.univ.erase i).image fun x => (x,row j x)
    have real : Realizable pent S := by
      refine ⟨row j,Set.mem_range_self _,fun x b hb => ?_⟩
      obtain ⟨u,_,he⟩ := Finset.mem_image.mp hb
      exact (congrArg (row j) (Prod.mk.inj he).1).symm.trans (Prod.mk.inj he).2
    obtain ⟨sub,small,fit⟩ := ok _ real
    obtain ⟨u,eu⟩ := short_message small
    refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · intro p hp
      rw [eu] at hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub hp)
      exact (Finset.mem_erase.mp hx).1
    change projection i (dec (store u)) = _
    rw [eu]
    apply Finset.filter_congr
    intro x hx
    rw [fit x (row j x) (Finset.mem_image_of_mem (fun y => (y,row j y)) hx)]
  have equal (i) : availableRows i = (menu i).image (view i) :=
    Finset.eq_of_subset_of_card_le (cover i) (Finset.card_image_le.trans_eq (nine i).symm)
  have inj : Function.Injective out := by
    intro u v he
    obtain ⟨i,hu,hv⟩ := common u v
    have hinj := Finset.card_image_iff.mp
      (show ((menu i).image (view i)).card = (menu i).card by rw [← equal,nine])
    exact hinj hu hv (congrArg (projection i) he)
  have get (u : Short) : ∃ j, out u = row j := by
    obtain ⟨j,hj⟩ := forced (out u) u (by
      intro i hi
      rw [equal]
      exact Finset.mem_image_of_mem (view i) hi)
    exact ⟨j,funext hj⟩
  choose code hc using get
  have hcode : Function.Injective code := by
    intro u v huv
    apply inj
    rw [hc,hc,huv]
  have le := Fintype.card_le_of_injective _ hcode
  simp [Short,Point] at le

#print axioms forced
#print axioms not_one

end SampleCompression.SeedResearch.Exchange.Pentagon
