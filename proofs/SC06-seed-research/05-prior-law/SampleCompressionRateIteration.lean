import SampleCompressionRateDual

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Keys in a product class split uniquely into disjoint blocks.
No independence restriction is imposed on either code or decoder. -/
variable {X : Type} {n : ℕ}

def Copies (H : Set (X → Bool)) (n : ℕ) : Set (Fin n × X → Bool) :=
  {f | ∀ i, (fun x => f (i,x)) ∈ H}

variable [Fintype X]

def pack (A : Fin n → Sample X) : Sample (Fin n × X) :=
  Finset.univ.filter fun p => (p.1.2,p.2) ∈ A p.1.1

def cut (T : Sample (Fin n × X)) (i : Fin n) : Sample X :=
  Finset.univ.filter fun p => ((i,p.1),p.2) ∈ T

lemma recover (T : Sample (Fin n × X)) : pack (cut T) = T := by
  ext ⟨⟨i,x⟩,b⟩
  simp [pack,cut]

lemma size_pack (A : Fin n → Sample X) :
    (pack A).card = ∑ i, (A i).card := by
  have bypart (i : Fin n) :
      (A i).card = ∑ x : X, ∑ b : Bool, if (x,b) ∈ A i then 1 else 0 := by
    rw [← Fintype.sum_prod_type' (fun (x : X) (b : Bool) => if (x,b) ∈ A i then 1 else 0)]
    simp
  unfold pack
  rw [Finset.card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (bypart i).symm

lemma pack_real {H : Set (X → Bool)} (A : Fin n → Cases H) :
    Realizable (Copies H n) (pack fun i => (A i).val) := by
  have ok (i : Fin n) := (A i).property
  unfold Realizable at ok
  choose f hf fits using ok
  refine ⟨fun p => f p.1 p.2,hf,?_⟩
  rintro ⟨i,x⟩ b hb
  exact fits i x b (Finset.mem_filter.mp hb).2

def readout (d : Table (Fin n × X)) (U : Fin n → Sample X) (i : Fin n) (x : X) :=
  d (pack U) (i,x)

lemma reward_full {H : Set (X → Bool)} {a : ℕ} {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : Compressible (Copies H n) a) :
    ∃ d : Table (Fin n × X), ∀ A : Fin n → Cases H,
      z^a ≤ ∑ U : Fin n → Sample X, ∏ i,
        prize z (A i).val (U i) (readout d U i) := by
  obtain ⟨e,d,good⟩ := hc
  refine ⟨d,fun A => ?_⟩
  let S := pack (fun i => (A i).val)
  let U := cut (e S)
  have eq : pack U = e S := recover _
  obtain ⟨sub,small,hits⟩ := good S (pack_real A)
  apply le_trans _ (Finset.single_le_sum
    (f := fun V : Fin n → Sample X => ∏ i, prize z (A i).val (V i) (readout d V i))
    (fun _ _ => Finset.prod_nonneg fun _ _ => prize_nonneg hz _ _ _) (Finset.mem_univ U))
  calc
    _ ≤ z^(pack U).card := pow_le_pow_of_le_one hz hz1 (by rw [eq]; exact small)
    _ = _ := by
      rw [size_pack,← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i _
      have us : U i ⊆ (A i).val := by
        rintro ⟨x,b⟩ hb
        exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mp hb).2)).2
      have ft : Fits (readout d U i) (A i).val := by
        intro x b hb
        unfold readout
        rw [eq]
        exact hits (i,x) b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
      exact (ite_eq_left (And.intro us ft)).symm

#print axioms reward_full

end
end SampleCompression.SeedResearch.Rate
