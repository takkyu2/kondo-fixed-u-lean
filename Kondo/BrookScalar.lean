module

public import Kondo.BrookFlip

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

theorem flight_zero (ht : 0 < T) (he : e ≠ 0) :
    (∫ t in (0:ℝ)..1/T, 1 * flight T e t ^ 2) ≤ 1/4 + 1/4 * (e^2)⁻¹ := by
  rw [flight_abs ht (p := fun _ => 1) (fun _ => rfl)]
  have h := flight_pos_zero (abs_pos.mpr he) T (by positivity : 0 ≤ 1/T)
  simpa only [one_mul,sq_abs] using h

theorem flight_one (ht : 0 < T) (he : e ≠ 0) :
    (∫ t in (0:ℝ)..1/T, delay T t * flight T e t ^ 2) ≤ 0 + 1 * (e^2)⁻¹ := by
  rw [flight_abs ht (p := delay T) (by intro t;rw [delay,delay,sub_sub_cancel,min_comm])]
  simpa only [one_mul,zero_add,sq_abs] using flight_pos_one (abs_pos.mpr he) ht

end Chrono

end Reduction

end Kondo
