module

public import Kondo.EstuaryValue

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

theorem area_off (he : e ≠ 0) (hr : r ≠ 0) (hne : e ≠ r) :
    Tendsto (fun d => poleArea d e r) (𝓝[>] (0:ℝ)) (𝓝 (pairArea e r)) := by
  have hn := sub_ne_zero.mpr hne
  have ha := ((angle_limit he).sub (angle_limit hr)).div_const (e-r)
  rw [← area_angle he hr,mul_div_cancel_left₀ _ hn] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [← area_sub (show 0 < d from hd),mul_div_cancel_left₀ _ hn]

end Chrono

end Reduction

end Kondo
