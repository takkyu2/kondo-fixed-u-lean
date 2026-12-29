module

public import Kondo.HazeVec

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

theorem twist_eval [DecidableEq I] {i : I} {d : I → ℝ} (hi : d i = 0)
    (A : Matrix I I ℝ) (c : ℝ) (j : I) :
    (A + (-c) • Kondo.comm (diagonal d) A) i j = (1+c*d j)*A i j := by
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,comm,Matrix.sub_apply,diagonal_mul,
    mul_diagonal,hi]
  ring

def leash (dt s : ℝ) (i j : Fin n) := 1 + (s/1024) * cycleDist dt i j

theorem leash_pos (hd : 0 < dt) (hs : 0 < s) (i j : Fin n) : 0 < leash dt s i j := by
  unfold leash cycleDist;positivity

theorem leash_le (_hd : 0 < dt) (hs : 0 < s) (i j : MeshBox m n) :
    leash dt s i.1 j.1 ≤ 1 + (s/1024) * meshDist dt i j := by
  unfold leash meshDist cubeDist
  gcongr
  exact le_add_of_nonneg_right (by positivity)

end Chrono

end Reduction

end Kondo
