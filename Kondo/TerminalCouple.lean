module

public import Kondo.TerminalBound
public import Kondo.TerminalSplit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Noise

variable {I D : Type} [Fintype I] [Fintype D] {C : I → I → ℝ} {U : D → List I → ℝ}
  {r b : ℝ}

theorem asym_coupled (h : Gaussian (asym C) b) (hs : ∀ q, Skew (U q))
    (hb : 0 ≤ b) (hr : 0 < r) (h₀ : ∀ q, |U q []| ≤ 1)
    (k : Small C U b r) (q : D) (W : List I) : |U q W| ≤ (b+r)^W.length := by
  obtain ⟨k⟩ := k.system hs hb hr
  choose c hc hg using fun d => (hs d).finite hr
  let m := ∑ d, c d
  have hm : 0 ≤ m := sum_nonneg fun d _ => hc d
  have hh (n : ℕ) : ∀ d, Test (asym C) b r (1 + m*(1/2)^n) (U d) := by
    induction n with
    | zero =>
      intro d
      rw [pow_zero,mul_one]
      exact Test.mono hb hr.le (h.free (hs d) (hg d)) ((single_le_sum (f:=c)
        (fun i _ => hc i) (mem_univ d)).trans (le_add_of_nonneg_left zero_le_one))
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact system_improve k h hs hb hr h₀ (by positivity) ih
  have ht : Tendsto (fun n : ℕ => 1 + m*(1/2)^n) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul m |>.const_add 1
  simpa only [one_mul] using (Test.limit ht (fun n => hh n q)).bound W

end Reduction

end Kondo
