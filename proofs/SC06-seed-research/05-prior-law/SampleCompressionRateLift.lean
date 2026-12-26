import SampleCompressionRateRound

namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

/-! Integer estimates. For a sample of size m ≥ 16k take u = floor(m/k).
The powers of u supplied by the extra messages offset the discount. -/
variable {k r b u m : ℕ}

lemma cube (hk : 10 ≤ k) : k^3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      _ ≤ 2*n^3 := by
        have h1 : 3*n^2 ≤ n^3/2 := Nat.le_div_iff_mul_le (by decide) |>.2
          (by nlinarith [Nat.mul_le_mul_right (n^2) hn])
        have h2 : 3*n+1 ≤ 3*n^2 := by nlinarith
        rw [show (n+1)^3 = n^3+3*n^2+(3*n+1) by ring]
        omega
      _ ≤ _ := by rw [pow_succ]; exact (Nat.mul_le_mul_left 2 ih).trans_eq (mul_comm _ _)

lemma room (hu : 16 ≤ u) (hk : 6*r+b+10 ≤ k) (hm : m+2 ≤ 2*u*k) :
    m*2^(b+4) * (m+2)^2 * 2^k * 2 * (4*u)^(2*r) ≤ u^k := by
  have high : 2^(b+8+2*k) ≤ u^(k-(3+3*r)) := by
    calc
      _ ≤ 2^(4*(k-(3+3*r))) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 16^(k-(3+3*r)) := by rw [pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left hu _
  have scale : (4*u)^(2*r) ≤ u^(3*r) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (show (4*u)^2 ≤ u^3 by
      nlinarith [Nat.mul_le_mul_right (u^2) hu]) _
  calc
    _ ≤ (2*u*k)*2^(b+4) * (2*u*k)^2 * 2^k * 2 * u^(3*r) := by
      have h : m ≤ 2*u*k := by omega
      gcongr
    _ = 2^(b+8+k) * k^3 * u^(3+3*r) := by ring
    _ ≤ 2^(b+8+k) * 2^k * u^(3+3*r) := by
      have hw := cube (k := k) (by omega)
      gcongr
    _ = 2^(b+8+2*k) * u^(3+3*r) := by ring
    _ ≤ u^(k-(3+3*r))*u^(3+3*r) := Nat.mul_le_mul_right _ high
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]

lemma enough (hu : 16 ≤ u) (hk : 6*r+b+10 ≤ k) (hm : m+2 ≤ 2*u*k) :
    (m:ℝ)*2^(b+4) ≤ (((m:ℝ)+2)^2)⁻¹ *
      (((2:ℝ)^k)⁻¹ * ((u:ℝ)^k*(discount u^r/2))) := by
  have h : 0 < u := by omega
  have step : (m:ℝ)*2^(b+4)*((m:ℝ)+2)^2*2^k*2*(4*(u:ℝ))^(2*r) ≤ (u:ℝ)^k := by
    exact_mod_cast room hu hk hm
  unfold discount
  rw [inv_pow,← pow_mul]
  field_simp
  linarith

#print axioms enough

end
end SampleCompression.SeedResearch.Rate
