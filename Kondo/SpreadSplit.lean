module

public import Kondo.SpreadCap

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

def bilinear (C : I → I → ℝ) (x y : I → ℝ) :=
  ∑ i, x i * ∑ j, y j * C i j

theorem bilinear_skew (hc : ∀ i j, C j i = -C i j) (x y : I → ℝ) :
    bilinear C y x = -bilinear C x y := by
  simp only [bilinear,Finset.mul_sum]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [hc i j];ring

@[simp] theorem bilinear_right (C : I → I → ℝ) (x : I → ℝ) (j : I) :
    bilinear C x (atom j) = ∑ i, x i * C i j := by simp [bilinear,atom]

@[simp] theorem bilinear_left (C : I → I → ℝ) (i : I) (x : I → ℝ) :
    bilinear C (atom i) x = ∑ j, x j * C i j := by simp [bilinear,atom]

theorem bilinear_atoms (C : I → I → ℝ) (i j : I) :
    bilinear C (atom i) (atom j) = C i j := by simp [bilinear,atom]

theorem cut_atoms (C : I → I → ℝ) (x : I → ℝ) (W : List (I → ℝ))
    (G : List (I → ℝ) → ℝ) :
    cut (bilinear C) x W G = ∑ i, x i * cut (bilinear C) (atom i) W G := by
  induction W generalizing G with
  | nil => simp
  | cons y W ih =>
    simp only [cut_cons,smul_eq_mul,mul_sub,sum_sub_distrib]
    rw [ih]
    congr 1
    simp only [bilinear_left]
    rw [bilinear,Finset.sum_mul]
    simp only [mul_assoc]

end Chrono

end Reduction

end Kondo
