module

public import Kondo.BrookTime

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

theorem exp_budget (he : 0 < e) (b : ℝ) :
    (∫ t in (0:ℝ)..b, Real.exp (-t*e)) ≤ e⁻¹ := by
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) b) :
      HasDerivAt (fun s => Real.exp (-s*e) / (-e)) (Real.exp (-t*e)) t := by
    convert (((hasDerivAt_id' t).neg.mul_const e).exp.div_const (-e)) using 1
    simp only [Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (fun t => Real.exp (-t*e)) by fun_prop).intervalIntegrable _ _)]
  rw [neg_zero,zero_mul,Real.exp_zero,div_neg,div_neg,one_div]
  linarith only [show 0 ≤ Real.exp (-b*e)/e by positivity]

theorem exp_moment (he : 0 < e) (t : ℝ) :
    t * Real.exp (-t*e)^2 ≤ e⁻¹ * Real.exp (-t*e) := by
  rw [sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (Real.exp_pos _) he,one_mul]
  linarith only [Real.add_one_le_exp (t*e)]

theorem flight_cont (T e : ℝ) : Continuous (flight T e) := by unfold flight;fun_prop

theorem flight_square (T e t : ℝ) :
    flight T e t ^ 2 ≤ Real.exp (-t*e)^2 :=
  pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (f_pos _ _))
    ((mul_le_mul_of_nonneg_left (f_le T (-e)) (Real.exp_pos _).le).trans_eq (mul_one _)) _

end Chrono

end Reduction

end Kondo
