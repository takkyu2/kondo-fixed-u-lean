module

public import Kondo.RillSpin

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

theorem wave_back (E : Levels (oneBody J)) (T : ℝ) (y i : V) :
    Continuous (back (1/T) (wave E T y) i) :=
  (wave_cont E T y i).comp (continuous_const.sub continuous_id')

theorem Lab.stationary_eq (z : Lab V) (x y : V) :
    z.stationary x y = strip (1/z.T) (fun i t =>
      wave z.E z.T x i t * wave z.E z.T y i (1/z.T-t) * z.staticPair i) := by
  simp only [stationary,strip,intervalIntegral.integral_mul_const]

theorem Lab.delay_eq (z : Lab V) (x y : V) :
    z.induced x y - z.stationary x y = strip (1/z.T) (fun i t =>
      wave z.E z.T x i t * wave z.E z.T y i (1/z.T-t) *
        (z.markedTime i t - z.staticPair i)) := by
  rw [Lab.stationary_eq]
  simp only [induced,each,strip,response,mul_sub,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hh := (wave_cont z.E z.T x i).mul (wave_back z.E z.T y i)
  exact (intervalIntegral.integral_sub ((hh.mul (z.time_cont i)).intervalIntegrable _ _)
    ((hh.mul continuous_const).intervalIntegrable _ _)).symm

def Expense (E : Levels (oneBody J)) (T : ℝ) :=
  (∀ i, power (1/T) (fun _ => 1) (wave E T i) ≤ 2/3) ∧
  (∀ i, power (1/T) (delay T) (wave E T i) ≤ 2)

end Chrono

end Reduction

end Kondo
