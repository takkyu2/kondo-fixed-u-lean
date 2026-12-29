module

public import Kondo.BrookSide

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

theorem exp_square (he : 0 < e) (b : ℝ) :
    (∫ t in (0:ℝ)..b, Real.exp (-t*e)^2) ≤ 1/4 + 1/4 * (e^2)⁻¹ := by
  have h (t : ℝ) : Real.exp (-t*e)^2 = Real.exp (-t*(2*e)) := by
    rw [sq,← Real.exp_add];congr 1;ring
  simp only [h]
  refine (exp_budget (show 0 < 2*e by positivity) b).trans ?_
  field_simp
  linarith only [sq_nonneg (e-1)]

theorem flight_pos_zero (he : 0 < e) (T : ℝ) (hb : 0 ≤ b) :
    (∫ t in (0:ℝ)..b, flight T e t ^ 2) ≤ 1/4 + 1/4 * (e^2)⁻¹ := by
  refine le_trans ?_ (exp_square he b)
  exact intervalIntegral.integral_mono_on hb (((flight_cont T e).pow 2).intervalIntegrable _ _)
    ((show Continuous (fun t => Real.exp (-t*e)^2) by fun_prop).intervalIntegrable _ _)
    (fun t _ => flight_square T e t)

end Chrono

end Reduction

end Kondo
