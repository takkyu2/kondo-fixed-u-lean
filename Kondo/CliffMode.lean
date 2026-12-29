module

public import Kondo.CliffTime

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {T e a b t : ℝ} {n : ℕ} {E : Levels (oneBody J)}

theorem orthogonal_unit (E : Levels (oneBody J)) (x : V) : ∑ k, E.U x k ^ 2 = 1 := by
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,sq] using
    congrArg (fun M : Matrix V V ℝ => M x x) E.right

theorem green_size (E : Levels (oneBody J)) (ht : 0 < T) (hn : 0 < n) (x y : Slot V n) :
    |onGrid E T n x y| ≤ 1 := by
  unfold onGrid freeGrid
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun k => (E.U x.2 k ^ 2 + E.U y.2 k ^ 2)/2) fun k _ => ?_).trans_eq ?_)
  · rw [mul_assoc (_*_) (Real.exp _),abs_mul,abs_mul]
    have hh := mul_le_of_le_one_right (mul_nonneg (abs_nonneg (E.U x.2 k))
      (abs_nonneg (E.U y.2 k))) (thermal_mode ht (tick_span ht hn x) (tick_span ht hn y) (E.e k))
    apply hh.trans
    nlinarith only [sq_nonneg (|E.U x.2 k| - |E.U y.2 k|),
      sq_abs (E.U x.2 k),sq_abs (E.U y.2 k)]
  rw [← Finset.sum_div,sum_add_distrib,orthogonal_unit,orthogonal_unit]
  norm_num

end Chrono

end Reduction

end Kondo
