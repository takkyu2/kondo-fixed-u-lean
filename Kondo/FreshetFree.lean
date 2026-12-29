module

public import Kondo.FreshetHalf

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

theorem flight_abs_le (T e t : ℝ) : |flight T e t| ≤ Real.exp (-t*e) := by
  rw [flight,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (f_pos _ _))]
  exact (mul_le_mul_of_nonneg_left (f_le _ _) (Real.exp_pos _).le).trans_eq (mul_one _)

theorem flight_missing (he : 0 < e) (T t : ℝ) :
    |flight T e t - occupied e t| = Real.exp (-t*e) * fermi T e := by
  rw [flight,occupied,ite_eq_left he,fermi_reflect,mul_sub,mul_one,sub_right_comm,
    sub_self,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (f_pos _ _))]

theorem fermi_price (ht : 0 < T) (e : ℝ) : fermi T e ≤ Real.exp (-(1/T)*e) := by
  rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm,
    Mesh.fermi_exp ht]
  exact f_le _ _

end Chrono

end Reduction

end Kondo
