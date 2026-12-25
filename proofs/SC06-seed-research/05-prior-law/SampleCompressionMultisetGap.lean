import SampleCompressionSliceDescent

/-! Exact minimum multiset witness for the nine-coordinate tail gap. -/
namespace SampleCompression.SeedResearch

def gapCounts (x : Fin 9) : ℕ := if x.val < 4 then 2 else 1

theorem gap_counts_total : (∑ x : Fin 9, gapCounts x) = 13 := by decide

theorem gap_counts_all_errors : ∀ E ∈ uniformTailErrorRows,
    (∑ x ∈ E, gapCounts x) = 2 := by
  intro E hE
  simp only [uniformTailErrorRows,Finset.mem_insert,Finset.mem_singleton] at hE
  rcases hE with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- An empty 1/8 tail for the four singleton and ten pair rows
requires at least thirteen draws; the shortest counts are unique. -/
private theorem five_pair_cover_four (e f g h i : ℕ)
    (ef : 0<e+f) (eg : 0<e+g) (eh : 0<e+h) (ei : 0<e+i)
    (fg : 0<f+g) (fh : 0<f+h) (fi : 0<f+i)
    (gh : 0<g+h) (gi : 0<g+i) (hi : 0<h+i) : 4≤e+f+g+h+i := by
  by_cases h₁ : e=0
  · omega
  by_cases h₂ : f=0
  · omega
  by_cases h₃ : g=0
  · omega
  by_cases h₄ : h=0
  · omega
  by_cases h₅ : i=0
  · omega
  omega

private theorem strict_count_positive (N x : ℕ) (h : N<8*x) : 0<x := by omega
private theorem strict_count_two (N x : ℕ) (hN : 8≤N) (h : N<8*x) : 2≤x := by omega

theorem minimal_gap_counts
    (a b c d e f g h i : ℕ)
    (hs₀ : a+b+c+d+e+f+g+h+i < 8*a)
    (hs₁ : a+b+c+d+e+f+g+h+i < 8*b)
    (hs₂ : a+b+c+d+e+f+g+h+i < 8*c)
    (hs₃ : a+b+c+d+e+f+g+h+i < 8*d)
    (hp₀₁ : a+b+c+d+e+f+g+h+i < 8*(e+f))
    (hp₀₂ : a+b+c+d+e+f+g+h+i < 8*(e+g))
    (hp₀₃ : a+b+c+d+e+f+g+h+i < 8*(e+h))
    (hp₀₄ : a+b+c+d+e+f+g+h+i < 8*(e+i))
    (hp₁₂ : a+b+c+d+e+f+g+h+i < 8*(f+g))
    (hp₁₃ : a+b+c+d+e+f+g+h+i < 8*(f+h))
    (hp₁₄ : a+b+c+d+e+f+g+h+i < 8*(f+i))
    (hp₂₃ : a+b+c+d+e+f+g+h+i < 8*(g+h))
    (hp₂₄ : a+b+c+d+e+f+g+h+i < 8*(g+i))
    (hp₃₄ : a+b+c+d+e+f+g+h+i < 8*(h+i)) :
    13 ≤ a+b+c+d+e+f+g+h+i ∧
    (a+b+c+d+e+f+g+h+i = 13 →
      a=2 ∧ b=2 ∧ c=2 ∧ d=2 ∧ e=1 ∧ f=1 ∧ g=1 ∧ h=1 ∧ i=1) := by
  let N := a+b+c+d+e+f+g+h+i
  have ha := strict_count_positive N a hs₀
  have hb := strict_count_positive N b hs₁
  have hc := strict_count_positive N c hs₂
  have hd := strict_count_positive N d hs₃
  have hfour := five_pair_cover_four e f g h i
    (strict_count_positive N (e+f) hp₀₁) (strict_count_positive N (e+g) hp₀₂)
    (strict_count_positive N (e+h) hp₀₃) (strict_count_positive N (e+i) hp₀₄)
    (strict_count_positive N (f+g) hp₁₂) (strict_count_positive N (f+h) hp₁₃)
    (strict_count_positive N (f+i) hp₁₄) (strict_count_positive N (g+h) hp₂₃)
    (strict_count_positive N (g+i) hp₂₄) (strict_count_positive N (h+i) hp₃₄)
  have ht : 8≤N := by dsimp [N]; omega
  have hae := strict_count_two N a ht hs₀
  have hbe := strict_count_two N b ht hs₁
  have hce := strict_count_two N c ht hs₂
  have hde := strict_count_two N d ht hs₃
  have hef := strict_count_two N (e+f) ht hp₀₁
  have hfg := strict_count_two N (f+g) ht hp₁₂
  have hgh := strict_count_two N (g+h) ht hp₂₃
  have hhi := strict_count_two N (h+i) ht hp₃₄
  have hie := strict_count_two N (e+i) ht hp₀₄
  clear hs₀ hs₁ hs₂ hs₃ hp₀₁ hp₀₂ hp₀₃ hp₀₄ hp₁₂ hp₁₃ hp₁₄ hp₂₃ hp₂₄ hp₃₄
  constructor
  · omega
  · intro heq
    have hsum : e+f+g+h+i = 5 := by omega
    have eqef : e+f=2 := by omega
    have eqfg : f+g=2 := by omega
    have eqgh : g+h=2 := by omega
    have eqhi : h+i=2 := by omega
    have eqie : i+e=2 := by omega
    omega

#print axioms gap_counts_total
#print axioms gap_counts_all_errors
#print axioms minimal_gap_counts

end SampleCompression.SeedResearch
