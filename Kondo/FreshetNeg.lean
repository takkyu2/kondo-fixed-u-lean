module

public import Kondo.FreshetPos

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

theorem missing_bound (ht : 0 < T) (he : e ≠ 0) (h : t ∈ Set.Icc 0 (mid T)) :
    |flight T e t - occupied e t| ≤ 2*T/|e| := by
  rcases he.lt_or_gt with hn|hp
  · rw [abs_of_neg hn];exact flight_late ht hn h.2
  rw [abs_of_pos hp];exact flight_early ht hp h.1

def missing (T e t : ℝ) := flight T e t - occupied e t

theorem missing_cont (T e : ℝ) : Continuous (missing T e) :=
  (flight_cont T e).sub (occupied_cont e)

theorem missing_sq (ht : 0 < T) (he : e ≠ 0) :
    (∫ t in (0:ℝ)..mid T, 1 * (missing T e t)^2) ≤ 0 + 2*T * (e^2)⁻¹ := by
  have h := intervalIntegral.integral_mono_on (mid_pos ht).le
    ((show Continuous (fun t => missing T e t ^ 2) from (missing_cont T e).pow 2).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (continuous_const (y := (2*T/|e|)^2) |>.intervalIntegrable _ _)
    (fun t hh => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (missing_bound ht he hh) _)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,div_pow,sq_abs] at h
  simp only [one_mul,zero_add]
  refine h.trans_eq ?_
  unfold mid
  field_simp

end Chrono

end Reduction

end Kondo
