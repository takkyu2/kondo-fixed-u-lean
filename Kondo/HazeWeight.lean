module

public import Kondo.HazeComm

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

theorem weighted_blur (q : Detailed E n dt T) (hs : 0 < s) (i : MeshBox m n) :
    ∑ j : MeshBox m n, (leash dt s i.1 j.1 * blur m n dt s i j)^2 ≤ 360*dt*s^4 := by
  have hd := q.step
  have hh := twisted_rows (layer_cut E n hd hs) (by positivity) (q.slice hs).2.1
    ((physical_local hd i).deriv_screen hs) (s/1024) i
  change (∑ j, ((blur m n dt s +
    (-(s/1024)) • Kondo.comm (diagonal (meshDist dt i)) (blur m n dt s)) i j)^2) ≤ _ at hh
  refine le_trans (sum_le_sum ?_) (hh.trans ?_)
  · intro j _
    rw [twist_eval (meshDist_diag dt i),mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (leash_pos hd hs _ _).le (leash_le hd hs i j) _) (sq_nonneg _)
  rw [show s/1024*(912/s) = 912/1024 by field_simp]
  linarith only [show 0 ≤ dt*s^4 by positivity]

end Chrono

end Reduction

end Kondo
