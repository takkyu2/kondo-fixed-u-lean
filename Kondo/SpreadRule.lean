module

public import Kondo.SpreadSplit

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

theorem pf_atoms_row (hc : ∀ i j, C j i = -C i j) (x : I → ℝ)
    (W U : List (I → ℝ)) :
    pf (bilinear C) (W ++ x::U) = ∑ i, x i * pf (bilinear C) (W ++ atom i::U) := by
  apply mul_left_cancel₀ (show (-1:ℝ)^W.length ≠ 0 by exact pow_ne_zero _ (by norm_num))
  have he (y : I → ℝ) : (-1:ℝ)^W.length * pf (bilinear C) (W ++ y::U) =
      pf (bilinear C) (y::(W++U)) :=
    ((pf_adj (bilinear_skew hc)).one [] y W U).symm
  rw [he,Finset.mul_sum,pf_cons,cut_atoms]
  exact sum_congr rfl fun i _ => by rw [mul_left_comm _ (x i),he,pf_cons]

theorem spread_pf_prefix (hc : ∀ i j, C j i = -C i j)
    (Y : List I) (W : List (I → ℝ)) :
    spread (fun u => pf C (Y++u)) W = pf (bilinear C) (Y.map atom ++ W) := by
  induction W generalizing Y with
  | nil =>
    rw [spread_nil,List.append_nil,List.append_nil]
    exact (pf_map _ atom Y (bilinear_atoms C)).symm
  | cons x W ih =>
    rw [spread_cons,pf_atoms_row hc]
    refine sum_congr rfl fun i _ => ?_
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.map_append,
      List.map_singleton] using congrArg (x i * ·) (ih (Y++[i]))

theorem spread_pf (hc : ∀ i j, C j i = -C i j) (W : List (I → ℝ)) :
    spread (pf C) W = pf (bilinear C) W :=
  spread_pf_prefix hc [] W

end Chrono

end Reduction

end Kondo
