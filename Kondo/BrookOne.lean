module

public import Kondo.BrookZero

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

theorem exp_weight (he : 0 < e) (hb : 0 ≤ b) :
    (∫ t in (0:ℝ)..b, t * Real.exp (-t*e)^2) ≤ (e^2)⁻¹ := by
  have hm := intervalIntegral.integral_mono_on hb
    ((show Continuous (fun t => t * Real.exp (-t*e)^2) by fun_prop).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    ((show Continuous (fun t => e⁻¹ * Real.exp (-t*e)) by fun_prop).intervalIntegrable _ _)
    (fun t _ => exp_moment he t)
  rw [intervalIntegral.integral_const_mul] at hm
  exact (hm.trans (mul_le_mul_of_nonneg_left (exp_budget he b)
    (by positivity))).trans_eq (by rw [← sq,inv_pow])

theorem delay_cont (T : ℝ) : Continuous (delay T) :=
  continuous_id'.min (continuous_const.sub continuous_id')

theorem flight_pos_one (he : 0 < e) (ht : 0 < T) :
    (∫ t in (0:ℝ)..1/T, delay T t * flight T e t ^ 2) ≤ (e^2)⁻¹ := by
  have hb : 0 ≤ 1/T := by positivity
  refine le_trans ?_ (exp_weight he hb)
  exact intervalIntegral.integral_mono_on hb
    (((delay_cont T).mul ((flight_cont T e).pow 2)).intervalIntegrable _ _)
    ((show Continuous (fun t => t * Real.exp (-t*e)^2) by fun_prop).intervalIntegrable _ _)
    (fun t h => mul_le_mul (min_le_left _ _) (flight_square T e t) (sq_nonneg _) h.1)

end Chrono

end Reduction

end Kondo
