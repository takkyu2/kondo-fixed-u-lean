module

public import Kondo.SpreadScale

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

theorem spread_row [Fintype J] (G : List I → ℝ) (W U : List (I → ℝ))
    (x : J → I → ℝ) (p : J → ℝ) :
    spread G (W ++ (∑ j, p j • x j) :: U) =
      ∑ j, p j * spread G (W ++ x j :: U) := by
  induction W generalizing G with
  | nil =>
    simp only [List.nil_append,spread_cons,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  | cons y W ih =>
    simp only [List.cons_append,spread_cons]
    simp_rw [ih,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem spread_single [Fintype J] (G : List I → ℝ) (W U : List (I → ℝ))
    (φ : J → I) (p : J → ℝ) :
    spread G (W ++ (∑ j, p j • atom (φ j)) :: U) =
      ∑ j, p j * spread G (W ++ atom (φ j) :: U) :=
  spread_row G W U _ p

theorem spread_scale (G : List I → ℝ) (W : List (I → ℝ)) (x : I → ℝ) (a : ℝ) :
    spread G ((a • x)::W) = a * spread G (x::W) := by
  simp only [spread_cons,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

end Chrono

end Reduction

end Kondo
