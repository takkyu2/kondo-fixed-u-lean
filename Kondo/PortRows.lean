module

public import Kondo.PortLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I L M D : Type} {C U F : I → I → ℝ} {B : L → L → ℝ}
  {T : I → L} {A : D → L} {Z : I → D} {dt : ℝ} {i : I}
  {G : List M → List L → ℝ} {V J R : I → Poly I M}

variable [Fintype I] [Fintype M]

theorem Split.combine (h : Split B T A Z C U) (dt : ℝ) (i : I) (w : I → ℝ) :
    (∑ k, dt*B (T i) (T k)*w k) -
    ∑ j, U i j * ∑ k, dt*B (A (Z j)) (T k)*w k =
    ∑ k, dt*C i k*w k := by
  simp only [Finset.mul_sum]
  rw [sum_comm (f := fun j k => U i j * (dt*B (A (Z j)) (T k)*w k)),← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [← h.high,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

theorem Split.pull (h : Split B T A Z C U) (dt : ℝ) (y : D) (w : I → ℝ) :
    (∑ k, dt*B (A y) (T k)*w k) =
      ∑ j, dt * B (A y) (A (Z j)) * ∑ k, U k j * w k := by
  simp only [h.right,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem Law.high_row (h : Law dt B T V G) (hd : Split B T A Z C U)
    (i : I) (m : List M) (Y : List L) :
    G m (T i::Y) - ∑ j, U i j * G m (A (Z j)::Y) =
    (cut B (T i) Y (G m) - ∑ j, U i j * cut B (A (Z j)) Y (G m)) +
      evalF (joined dt C V i) (insertions G T m Y) := by
  have he := hd.combine dt i (fun k => evalF (V k) (insertions G T m Y))
  simp only [← h.root, remainder,mul_sub,sum_sub_distrib] at he
  rw [joined_eval]
  linarith only [he]

end Reduction

end Kondo
