module

public import Kondo.GlowCost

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

theorem Cells.product (h : Cells B b) (ha : schur A ≤ a) (hb : 0 ≤ b) :
    Cells (A*B) (a*b) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right ((Mesh.schur_row _ i).trans ha) hb))
  rw [Finset.sum_mul]
  exact sum_le_sum fun k _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h _ j) (abs_nonneg _)

theorem Pass.error (h : Pass dt s F P) (he : H = dt • (F*B))
    (hb : Cells B b) (hp : 0 ≤ b) :
    Cells (H - P*H) (677/s*b) := by
  rw [he,mul_smul_comm,← smul_sub,← Matrix.mul_assoc,← sub_mul,← smul_mul_assoc]
  exact hb.product h.high hp

theorem Cells.rebuild (h : Cells (H-P*H) a) (hp : Cells (P*H) b) : Cells H (a+b) := by
  have hh := h.add hp
  rw [sub_add_cancel] at hh
  exact hh

end Chrono

end Reduction

end Kondo
