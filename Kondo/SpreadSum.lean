module

public import Kondo.StepBounds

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

/-- Multilinear extension of an electronic field functional. -/
def spread (G : List I → ℝ) (W : List (I → ℝ)) : ℝ :=
  List.rec (motive := fun _ => (List I → ℝ) → ℝ) (fun F => F [])
    (fun f _ ih F => ∑ i, f i * ih (fun y => F (i::y))) W G

@[simp] theorem spread_nil (G : List I → ℝ) : spread G [] = G [] := rfl

theorem spread_cons (G : List I → ℝ) (x : I → ℝ) (W : List (I → ℝ)) :
    spread G (x::W) = ∑ i, x i * spread (fun y => G (i::y)) W := rfl

theorem spread_sub (G H : List I → ℝ) (W : List (I → ℝ)) :
    spread (fun u => G u - H u) W = spread G W - spread H W := by
  induction W generalizing G H with
  | nil => rfl
  | cons x W ih =>
    simp only [spread_cons,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by
      rw [ih (fun u => G (i::u)) (fun u => H (i::u)),mul_sub]

theorem spread_mul (G : List I → ℝ) (a : ℝ) (W : List (I → ℝ)) :
    spread (fun u => a * G u) W = a * spread G W := by
  induction W generalizing G with
  | nil => rfl
  | cons x W ih =>
    simp only [spread_cons,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [ih (fun u => G (i::u)),mul_left_comm]

end Chrono

end Reduction

end Kondo
