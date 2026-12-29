module

public import Kondo.EstuaryDiff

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

def poleAngle (e : ℝ) := if 0 < e then -(Real.pi/2) else Real.pi/2

theorem angle_up (he : 0 < e) :
    Tendsto (fun d => Real.arctan (e/d)) (𝓝[>] (0:ℝ)) (𝓝 (Real.pi/2)) := by
  have hh : Tendsto (fun d => e/d) (𝓝[>] (0:ℝ)) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop he
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hh

theorem angle_limit (he : e ≠ 0) :
    Tendsto (fun d => -Real.arctan (e/d)) (𝓝[>] (0:ℝ)) (𝓝 (poleAngle e)) := by
  rcases he.lt_or_gt with hn|hp
  · rw [poleAngle,ite_eq_right (not_lt.mpr hn.le)]
    simpa only [neg_div,Real.arctan_neg] using angle_up (neg_pos.mpr hn)
  rw [poleAngle,ite_eq_left hp]
  exact (angle_up hp).neg

end Chrono

end Reduction

end Kondo
