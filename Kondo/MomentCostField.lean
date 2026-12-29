module

public import Kondo.MomentCostProduct

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace MomentCost

open Gas Readout Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Z : Op V} {g v u T h s : ℝ} {m : ℕ}

open Thermo

theorem savings (o : V → ℕ) (hj : ∀ i j, J i j = J j i)
    (u T s : ℝ) (f : V → ℝ) :
    free (H o J 0 u) T - free (H o J 0 u - s • M f) T =
      T * ∑ i, Real.log (Real.cosh (s/T*f i/2)) := by
  have hh := Thermo.positive (H_trans o J 0 u hj) T
  have hp : 0 < ∏ i, Real.cosh (s/T*f i/2) :=
    prod_pos (fun _ _ => Real.cosh_pos _)
  rw [free,free,heat_product,Real.log_mul hh.ne' hp.ne',
    Real.log_prod (fun i _ => (Real.cosh_pos _).ne')]
  ring

theorem field_gain (o : V → ℕ) (hj : ∀ i j, J i j = J j i)
    (u s : ℝ) (ht : 0 < T) (f : V → ℝ) :
    free (H o J 0 u) T - free (H o J 0 u - s • M f) T ≤
      s^2/(8*T) * ∑ i, f i^2 := by
  rw [savings o hj _ _ _,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh := (Real.log_le_iff_le_exp (Real.cosh_pos _)).mpr
    (Real.cosh_le_exp_half_sq (s/T*f i/2))
  apply (mul_le_mul_of_nonneg_left hh ht.le).trans_eq
  field_simp
  ring

end MomentCost

end Kondo
