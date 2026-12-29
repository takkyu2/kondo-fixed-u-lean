module

public import Kondo.CapeFactor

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

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

def moment (ω : Op V →ₗ[ℝ] ℝ) (f : V → ℝ) (t : ℝ) := ω (weight f t)

theorem moment_positive (hω : State ω) (f : V → ℝ) (t : ℝ) : 0 < moment ω f t := by
  let d := fun z => Real.exp (t*Readout.value f z)
  obtain ⟨z,_,hz⟩ := exists_min_image (univ : Finset (Kondo.Config V)) d univ_nonempty
  have hh := diag_le hω (f:=fun _ => d z) (fun x => hz x (mem_univ _))
  rw [diag_const hω] at hh
  exact (Real.exp_pos _).trans_le hh

theorem moment_zero (hω : State ω) (f : V → ℝ) : moment ω f 0 = 1 := by
  simp [moment,weight,hω.1]

theorem weight_deriv (f : V → ℝ) (t : ℝ) :
    HasDerivAt (weight f) (M f * weight f t) t := by
  let v (t : ℝ) (x : Kondo.Config V) := Real.exp (t*Readout.value f x)
  have hv : HasDerivAt v (fun x => Readout.value f x * v t x) t := by
    refine hasDerivAt_pi.mpr fun x => ?_
    simpa only [v,one_mul,mul_comm] using! ((hasDerivAt_id' t).mul_const
      (Readout.value f x)).exp
  rw [diag_M,weight,diagonal_mul_diagonal]
  exact (diagonalLinearMap (Kondo.Config V) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    _ hv

theorem moment_deriv (ω : Op V →ₗ[ℝ] ℝ) (f : V → ℝ) (t : ℝ) :
    HasDerivAt (moment ω f) (ω (M f * weight f t)) t :=
  ω.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (weight_deriv f t)

end Impulse

end Reduction

end Kondo
