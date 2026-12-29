module

public import Kondo.SpreadPf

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

variable {D : Type} (q : (D → ℝ) →ₗ[ℝ] ℝ)

theorem spread_line (W : List (I → ℝ)) (F : List I → D → ℝ) :
    spread (fun u => q (F u)) W = q (fun d => spread (fun u => F u d) W) := by
  induction W generalizing F with
  | nil => rfl
  | cons x W ih =>
    simp only [spread_cons]
    rw [show (fun d => ∑ i, x i * spread (fun y => F (i::y) d) W) =
      ∑ i, x i • (fun d => spread (fun y => F (i::y) d) W) by ext; simp,
      map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,ih (fun u => F (i::u))]
    rfl

theorem cut_line (K : J → J → ℝ) (i : J) (W : List J) (F : List J → D → ℝ) :
    cut K i W (fun u => q (F u)) = q (fun d => cut K i W (fun u => F u d)) := by
  induction W generalizing F with
  | nil => exact (map_zero q).symm
  | cons j W ih =>
    rw [cut_cons,ih (fun u => F (j::u))]
    exact ((map_sub q (K i j • F W)
      (fun d => cut K i W (fun u => F (j::u) d))).trans (by rw [map_smul])).symm

end Chrono

end Reduction

end Kondo
