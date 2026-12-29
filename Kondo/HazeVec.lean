module

public import Kondo.HazeRow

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

theorem scaled_square (ha : Mesh.Rows A a) (c : ℝ) : Mesh.Rows (c • A) (c^2 * a) := by
  intro i
  simp only [Matrix.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _)

theorem twisted_rows (ha : Mesh.Rows A a) (ha' : 0 ≤ a) (hb : schur A ≤ 1)
    (hz : schur (Kondo.comm Z A) ≤ b) (c : ℝ) :
    Mesh.Rows (A*A + (-c) • Kondo.comm Z (A*A)) ((2 + 8*(c*b)^2)*a) := by
  rw [comm_right]
  have h := squared_sum (left_square hb ha ha') (scaled_square
    (squared_sum (left_square hz ha ha') (right_square hz ha)) (-c))
  convert h using 1
  ring

def blur (m n : ℕ) (dt s : ℝ) :=
  screen (omega m n dt) s * screen (omega m n dt) s

theorem blur_schur (q : Detailed E n dt T) (hs : 0 < s) :
    schur (blur m n dt s) ≤ 1 := by
  have h := (q.slice hs).2.1
  exact (schur_prod h h).trans_eq (one_mul _)

theorem blur_rows (q : Detailed E n dt T) (hs : 0 < s) :
    Mesh.Rows (blur m n dt s) (36*dt*s^4) := by
  have h := (q.slice hs).2.1
  simpa using! left_square h (layer_cut E n q.step hs) (by have := q.step; positivity)

end Chrono

end Reduction

end Kondo
