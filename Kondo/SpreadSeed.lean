module

public import Kondo.SpreadPull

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

variable {X : Type} {dt g u : ℝ} {φ : X → ℝ} {f : Obs X}

def plant (s : List X) (dt g : ℝ) (φ : X → ℝ) :
    (List (Gas.Field X) → ℝ) →ₗ[ℝ] Gas.State X Mark (Gas.Field X) where
  toFun G := sow G dt g φ s
  map_add' G H := by
    induction s with
    | nil => ext; simp [sow_nil,bottom]
    | cons x s ih => rw [sow_cons,ih,map_add,sow_cons,sow_cons]
  map_smul' a G := by
    induction s with
    | nil => ext; simp [sow_nil,bottom,mul_left_comm]
    | cons x s ih => rw [sow_cons,ih,map_smul,sow_cons]

def harvest (s : List X) (dt g u : ℝ) (φ : X → ℝ) (f : Obs X)
    (l : List (Token X)) : (List (Gas.Field X) → ℝ) →ₗ[ℝ] ℝ where
  toFun G := Reduction.seed s dt g u φ f l G
  map_add' G H := by
    change product4 _ _ _ (plant s dt g φ (G+H) _) [] = _
    rw [map_add,LinearMap.add_apply,map_add,Pi.add_apply]
    rfl
  map_smul' a G := by
    change product4 _ _ _ (plant s dt g φ (a • G) _) [] = _
    rw [map_smul,LinearMap.smul_apply,map_smul,Pi.smul_apply]
    rfl

end Chrono

end Reduction

end Kondo
