module

public import Kondo.HazeNorm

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

variable {I V : Type} [Fintype I] [Fintype V] {A B Z : Matrix I I ℝ}
  {a b c d e dt s t T : ℝ} {m n : ℕ} {E : Levels (oneBody (cubeJ m))}

variable {P Q : Matrix (Slot V n) (Slot V n) ℝ}

theorem span_mix (ha : schur P ≤ 1) (hb : ∀ i, span (Q i) ≤ b) (i : Slot V n) :
    span ((P*Q) i) ≤ b := by
  unfold span
  have hn : 0 ≤ b := (sum_nonneg fun _ _ => nonneg _).trans (hb i)
  simp only [Matrix.mul_apply]
  refine (sum_le_sum (fun k _ => size_convex (P i) (fun v j => Q v (k,j)))).trans ?_
  rw [sum_comm]
  simp_rw [← Finset.mul_sum]
  refine (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hn ((Mesh.schur_row _ _).trans ha)

theorem tax_cap (x : I → ℝ) : tax x ≤ Fintype.card I * size x := by
  have hh (i : I) : |x i| ≤ size x := by
    apply le_of_sq_le_sq _ (nonneg _)
    rw [sq_abs,size_sq]
    exact single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact (sum_le_sum (fun i _ => hh i)).trans_eq (by simp)

end Chrono

end Reduction

end Kondo
