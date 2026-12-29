module

public import Kondo.HazeSize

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

def damp (V : Type) [Fintype V] (dt : ℝ) := (Fintype.card V:ℝ)*(6*Real.sqrt dt)

theorem damp_nn (V : Type) [Fintype V] (dt : ℝ) : 0 ≤ damp V dt := by
  unfold damp;positivity

theorem Lab.damp_limit (z : Lab V) :
    Tendsto (fun n => damp V (z.dt n)) atTop (𝓝 0) := by
  simpa [damp] using! (z.limit.sqrt.const_mul 6).const_mul (Fintype.card V:ℝ)

theorem time_size_le (x : Slot V n → ℝ) (k : Fin n) : size (fun i => x (k,i)) ≤ size x := by
  apply le_of_sq_le_sq _ (nonneg _)
  rw [size_sq,size_sq,Fintype.sum_prod_type]
  exact single_le_sum (f := fun t => ∑ i, x (t,i)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ k)

theorem size_blur (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1)
    (i : MeshBox m n) : size (blur m n dt s i) ≤ 6*Real.sqrt dt := by
  have hd := q.step
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,mul_pow,Real.sq_sqrt hd.le]
  refine (blur_rows q hs i).trans ?_
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.le hl)).trans_eq (by ring)

end Chrono

end Reduction

end Kondo
