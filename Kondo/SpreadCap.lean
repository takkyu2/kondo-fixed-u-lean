module

public import Kondo.SpreadFlip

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

variable {I J L : Type} [Fintype I] {G H : List I → ℝ} {C : I → I → ℝ}
  {W U : List (I → ℝ)} {x y : I → ℝ} {a b : ℝ} {R : J → I → ℝ} {M : List J}

def tax (x : I → ℝ) := ∑ i, |x i|

theorem tax_nn (x : I → ℝ) : 0 ≤ tax x := sum_nonneg fun _ _ => abs_nonneg _

theorem spread_crude (h : ∀ Y : List I, Y.length = W.length → |G Y| ≤ a) :
    |spread G W| ≤ a * (W.map tax).prod := by
  induction W generalizing G with
  | nil => simpa using h [] rfl
  | cons x W ih =>
    rw [spread_cons,List.map_cons,List.prod_cons,mul_left_comm,tax,Finset.sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ih (G := fun u => G (i::u)) (fun Y he => h _ (by simp [he]))

end Chrono

end Reduction

end Kondo
