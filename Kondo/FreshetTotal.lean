module

public import Kondo.FreshetError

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

theorem occupied_zero (e b : ℝ) :
    (∫ t in (0:ℝ)..b, 1 * occupied e t ^ 2) ≤ 1/4 + 1/4 * (e^2)⁻¹ := by
  by_cases h : 0 < e
  · simp only [occupied,ite_eq_left h,one_mul]
    exact exp_square h _
  simp only [occupied,ite_eq_right h,zero_pow (by decide : 2 ≠ 0),mul_zero,
    intervalIntegral.integral_zero]
  positivity

theorem occupied_one (e : ℝ) (hb : 0 ≤ b) :
    (∫ t in (0:ℝ)..b, t * occupied e t ^ 2) ≤ 0 + 1 * (e^2)⁻¹ := by
  by_cases h : 0 < e
  · simp only [occupied,ite_eq_left h,one_mul,zero_add]
    exact exp_weight h hb
  simp only [occupied,ite_eq_right h,zero_pow (by decide : 2 ≠ 0),mul_zero,
    intervalIntegral.integral_zero]
  positivity

end Chrono

end Reduction

end Kondo
