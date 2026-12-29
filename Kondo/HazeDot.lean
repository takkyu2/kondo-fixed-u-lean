module

public import Kondo.BeamPair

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

theorem dot_square (x y : I → ℝ) :
    (x ⬝ᵥ y)^2 ≤ (∑ k, |x k|) * ∑ k, |x k| * y k ^ 2 := by
  rw [← sq_abs,dotProduct]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs ..) _).trans ?_
  simp only [abs_mul]
  simpa only [sq_abs] using weighted_cs (fun k => abs_nonneg (x k)) (fun k => |y k|)

theorem product_square (ha : schur A ≤ a) (B : Matrix I I ℝ) (i j : I) :
    (A*B) i j ^ 2 ≤ a * ∑ k, |A i k| * B k j ^ 2 := by
  have h := dot_square (A i) (fun k => B k j)
  exact h.trans (mul_le_mul_of_nonneg_right ((Mesh.schur_row A i).trans ha) (by positivity))

theorem left_square (ha : schur A ≤ a) (hb : Mesh.Rows B b) (hb' : 0 ≤ b) :
    Mesh.Rows (A*B) (a^2*b) := by
  have ha' := (schur_pos A).trans ha
  intro i
  refine (sum_le_sum (fun j _ => product_square ha B i j)).trans ?_
  rw [← Finset.mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Mesh.schur_row A i).trans ha) hb')
  rw [Finset.sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)

end Chrono

end Reduction

end Kondo
