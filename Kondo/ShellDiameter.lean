module

public import Kondo.ShellDistance
public import Kondo.ShellPointwise

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {m n : ℕ} {dt T s t r e a x : ℝ} {E : Levels (oneBody (cubeJ m))}

def boxSize (m : ℕ) (T : ℝ) := 1/T+3*((4*m+6:ℕ):ℝ)

theorem boxSize_pos (m : ℕ) (ht : 0 < T) : 0 < boxSize m T := by
  unfold boxSize
  positivity

theorem diameter (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (x y : Fin n × Cube m) :
    meshDist dt x y ≤ boxSize m T := by
  apply add_le_add
  · rw [cycleDist,← hn,mul_comm]
    apply mul_le_mul_of_nonneg_right _ hd.le
    exact_mod_cast (show arc n x.1.val y.1.val ≤ n by unfold arc;omega)
  have he : ∀ a, (lapDist (x.2 a) (y.2 a):ℝ) ≤ ((4*m+6:ℕ):ℝ) := by
    intro a
    exact_mod_cast (show lapDist (x.2 a) (y.2 a) ≤ 4*m+6 by unfold lapDist arc;omega)
  refine (sum_le_sum (s := univ) fun a _ => he a).trans_eq ?_
  simp [Axis]
  ring

theorem diameter_comm (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (ht : 0 < T)
    (x : Fin n × Cube m) {A : Matrix (Fin n × Cube m) (Fin n × Cube m) ℝ}
    (h : schur A ≤ 1/boxSize m T) :
    schur (comm (diagonal (meshDist dt x)) A) ≤ 1 := by
  have hp := boxSize_pos m ht
  refine (deriv_edge _ (boxSize m T) hp (fun i j _ =>
    (meshDist_lip hd _ i j).trans (diameter hd hn i j))).trans ?_
  exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by field_simp)

end Mesh

end Kondo
