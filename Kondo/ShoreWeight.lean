module

public import Kondo.ShoreEdge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

variable {ω : Op V →ₗ[ℝ] ℝ} {r : ℝ} {i j : V}

theorem near.quadratic (h : near ω r) (hω : State ω) (f : V → ℝ) :
    |∑ i, ∑ j, f i * f j * links ω i j| ≤ r * ∑ i, f i^2 := by
  let d := fun i j => f i^2 * |links ω i j|
  have he : (∑ i, ∑ j, d i j) ≤ r * ∑ i, f i^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [show ∑ j, d i j = f i^2 * ∑ j, |links ω i j| by simp [d,Finset.mul_sum],mul_comm r]
    exact mul_le_mul_of_nonneg_left (h.links_le i) (sq_nonneg _)
  have hu : |∑ i, ∑ j, f i*f j*links ω i j| ≤ ∑ i, ∑ j, (d i j + d j i)/2 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [abs_mul,abs_mul]
    have hp : |f i| * |f j| ≤ (f i^2 + f j^2)/2 := by
      nlinarith only [sq_nonneg (|f i| - |f j|),sq_abs (f i),sq_abs (f j)]
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq
      (by unfold d; rw [links_symm hω j i];ring)
  simp only [← Finset.sum_div,sum_add_distrib] at hu
  rw [sum_comm (f:=fun i j => d j i)] at hu
  linarith only [he,hu]

end Impulse

end Reduction

end Kondo
