module

public import Kondo.BrookMixed

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

def mid (T : ℝ) := (1/T)/2

theorem mid_pos (ht : 0 < T) : 0 < mid T := by unfold mid;positivity

theorem mid_back (T : ℝ) : 1/T - mid T = mid T := by unfold mid;ring

theorem exponential_small (ht : 0 < T) (he : 0 < e) :
    Real.exp (-mid T*e) ≤ 2*T/e := by
  rw [neg_mul,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) he,one_mul]
  have hl : mid T*e ≤ Real.exp (mid T*e) := by linarith only [Real.add_one_le_exp (mid T*e)]
  exact le_trans (show e ≤ 2*T*(mid T*e) by unfold mid; field_simp;exact le_rfl)
    (mul_le_mul_of_nonneg_left hl (by positivity))

def occupied (e : ℝ) (t : ℝ) := if 0 < e then Real.exp (-t*e) else 0

theorem occupied_cont (e : ℝ) : Continuous (occupied e) := by
  unfold occupied
  by_cases h : 0 < e
  · simp only [ite_eq_left h];fun_prop
  simp only [ite_eq_right h];exact continuous_const

end Chrono

end Reduction

end Kondo
