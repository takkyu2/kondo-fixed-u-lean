module

public import Kondo.HazeDot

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

theorem right_square (hb : schur B ≤ b) (ha : Mesh.Rows A a) :
    Mesh.Rows (A*B) (b^2*a) := by
  have hb' := (schur_pos B).trans hb
  have ht : schur Bᵀ ≤ b := by rw [schur_sym];exact hb
  intro i
  have hh (j : I) := product_square ht Aᵀ j i
  rw [← transpose_mul] at hh
  simp only [Matrix.transpose_apply] at hh
  refine (sum_le_sum (fun j _ => hh j)).trans ?_
  rw [← Finset.mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha i) hb')
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((Mesh.schur_row B k).trans hb) (sq_nonneg _)

theorem squared_sum (ha : Mesh.Rows A a) (hb : Mesh.Rows B b) :
    Mesh.Rows (A+B) (2*a + 2*b) := by
  intro i
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ha i) (show (0:ℝ) ≤ 2 by norm_num))
    (mul_le_mul_of_nonneg_left (hb i) (by norm_num)))
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => by rw [Matrix.add_apply]; nlinarith [sq_nonneg (A i j-B i j)]

end Chrono

end Reduction

end Kondo
