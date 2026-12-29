module

public import Kondo.FreshetFree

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

theorem flight_early (ht : 0 < T) (he : 0 < e) (h : 0 ≤ t) :
    |flight T e t - occupied e t| ≤ 2*T/e := by
  rw [flight_missing he]
  have h1 : Real.exp (-t*e) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) he.le)
  refine (mul_le_mul h1 (fermi_price ht e) (f_pos _ _) zero_le_one).trans ?_
  rw [one_mul]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (half_le_self (by positivity : 0 ≤ 1/T))) he.le)).trans
    (exponential_small ht he)

theorem flight_late (ht : 0 < T) (he : e < 0) (h : t ≤ mid T) :
    |flight T e t - occupied e t| ≤ 2*T/(-e) := by
  rw [occupied,ite_eq_right (not_lt.mpr he.le),sub_zero]
  have he' := neg_pos.mpr he
  have hh := flight_abs_le T (-e) (1/T-t)
  rw [flight_turn ht,neg_neg] at hh
  refine hh.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg ?_) he'.le)).trans (exponential_small ht he'))
  exact (mid_back T).symm.le.trans (sub_le_sub_left h _)

end Chrono

end Reduction

end Kondo
