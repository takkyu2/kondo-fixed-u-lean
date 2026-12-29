module

public import Kondo.LagScalar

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

theorem developed (X Y : Op V) (T t : ℝ) :
    L.equilibrium T (Slab.motion A X t * Y) =
    ∑ i, ∑ j, along L T t i j * (L.rep X i j * L.rep Y j i) := by
  rw [Levels.equilibrium,L.avg_eq,L.rep_mul]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Slab.motion,L.rep_mul,L.rep_mul,Slab.exp_chart,Slab.exp_chart,
    Matrix.mul_diagonal,Matrix.diagonal_mul,along,
    show t*(L.e i - L.e j) = t*L.e i + -t*L.e j by ring,Real.exp_add]
  ring

theorem forward_gap (ht : 0 < T) (hs : 0 ≤ t) (hl : t ≤ 1/T)
    (ha : 0 < a) (hx : Cap (comm X A) a) (hy : Cap Y 1) :
    |L.equilibrium T (Slab.motion A X t * Y) - L.equilibrium T (X*Y)| ≤ t * (2*a) := by
  rw [developed,Levels.equilibrium,L.avg_eq,L.rep_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (double_bound L T ha hx hy) hs)
  simp only [Matrix.mul_apply,Finset.mul_sum,← sum_sub_distrib,← sub_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => drift_entry L ht hs hl X Y _ i))

end Chrono

end Reduction

end Kondo
