module

public import Kondo.EstuaryDiag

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

variable {σ : ℝ → ℝ} {S : V → ℝ}

open DOS
variable {η : V → ℝ}

theorem repeated_decay (e : ℝ) :
    Tendsto (fun t => t/(e^2+t^2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [← one_div,div_le_div_iff₀ (by positivity) ht]
  linarith only [sq_nonneg e]

theorem area_diag (hd : 0 < d) (e : ℝ) : poleArea d e e = -(d/(e^2+d^2)) := by
  rw [poleArea,integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ h => double_deriv e (hd.trans_le h)) (double_int hd _ _) (repeated_decay e),
    zero_sub]

end Chrono

end Reduction

end Kondo
