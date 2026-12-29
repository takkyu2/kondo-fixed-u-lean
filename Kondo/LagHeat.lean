module

public import Kondo.LagSwap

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

open Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

theorem exp_rise (s : ℝ) : Real.exp s - 1 ≤ s * Real.exp s := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  linarith only [he]

theorem drift (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p * Real.exp (b*s) = q)
    (ht : 0 ≤ t) (hl : t ≤ b) :
    |p * Real.exp (t*s) - p| ≤ t*(p+q)* |s| := by
  have hx : p * Real.exp (t*s) ≤ p+q := by
    rcases le_total 0 s with hs|hs
    · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hl hs)) hp).trans (h.le.trans (le_add_of_nonneg_left hp))
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hs)
    exact (mul_le_mul_of_nonneg_left he hp).trans (by linarith)
  rw [abs_le]
  constructor
  · have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*s)) hp
    linarith only [ha,mul_le_mul_of_nonneg_left (neg_abs_le s)
      (mul_nonneg ht hp),show 0 ≤ t*q* |s| by positivity]
  have hb := mul_le_mul_of_nonneg_left (exp_rise (t*s)) hp
  linarith only [hb,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ t* |s|),
    mul_le_mul_of_nonneg_left (le_abs_self s) (by positivity : 0 ≤ t*p*Real.exp (t*s))]

end Chrono

end Reduction

end Kondo
