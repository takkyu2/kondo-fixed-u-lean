module

public import Kondo.SpreadSum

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

def spreadMap (W : List (I → ℝ)) : (List I → ℝ) →ₗ[ℝ] ℝ where
  toFun G := spread G W
  map_add' G H := by
    have h := spread_sub (G+H) H W
    change spread (G+H-H) _ = _ at h
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  map_smul' a G := spread_mul G a W

theorem spread_app (G : List I → ℝ) (W U : List (I → ℝ)) :
    spread G (W++U) = spread (fun u => spread (fun v => G (u++v)) U) W := by
  induction W generalizing G with
  | nil => rfl
  | cons x W ih =>
    simp only [List.cons_append,spread_cons]
    exact sum_congr rfl fun i _ => congrArg (x i * ·) (ih (fun u => G (i::u)))

def atom (i : I) : I → ℝ := fun j => if j = i then 1 else 0

theorem spread_atom (G : List I → ℝ) (i : I) (W : List (I → ℝ)) :
    spread G (atom i::W) = spread (fun u => G (i::u)) W := by simp [spread_cons,atom]

theorem spread_prefix (G : List I → ℝ) (Y : List I) (W : List (I → ℝ)) :
    spread G (Y.map atom ++ W) = spread (fun u => G (Y++u)) W := by
  induction Y generalizing G with
  | nil => rfl
  | cons i Y ih => rw [List.map_cons,List.cons_append,spread_atom,ih]; rfl

theorem spread_atoms (G : List I → ℝ) (Y : List I) : spread G (Y.map atom) = G Y := by
  simpa using spread_prefix G Y []

end Chrono

end Reduction

end Kondo
