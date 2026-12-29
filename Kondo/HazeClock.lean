module

public import Kondo.HazeSum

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

theorem leash_sum (hd : 0 < dt) (hd' : dt ≤ 1) (hs : 0 < s) (hs' : s ≤ 1)
    (i : Fin n) :
    ∑ j, (leash dt s i j)⁻¹ ^ 2 ≤ 8192/(dt*s) := by
  let a := (s/1024)*dt
  have ha : 0 < a := by unfold a; positivity
  have hu : a ≤ 1 := by
    exact (mul_le_of_le_one_right (by positivity) hd').trans (by linarith)
  have he (j : Fin n) : (leash dt s i j)⁻¹ = dropAt a (arc n i.val j.val) := by
    simp only [leash,cycleDist,dropAt,a,mul_assoc]
  simp_rw [he]
  exact (sum_arc i (fun k => dropAt a k ^ 2) (fun _ => sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left (drop_sum ha hu _) (by norm_num)).trans_eq
      (by unfold a; field_simp;ring))

end Chrono

end Reduction

end Kondo
