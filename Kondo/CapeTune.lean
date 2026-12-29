module

public import Kondo.CapeSlope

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

variable {p : ℝ}

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

theorem adjusted [dv : DecidableEq V] (f : V → ℝ) (t r : ℝ) :
    diagonal (fun z => Real.exp (t*Readout.value f z - r)) =
      Real.exp (-r) • weight f t := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  rw [weight,← diagonal_smul]
  congr 1
  funext z
  rw [Pi.smul_apply,smul_eq_mul,← Real.exp_add]
  congr 1
  ring

theorem Mild.generate [dv : DecidableEq V] (H : Mild ω g p)
    (hω : State ω) (hf : ∀ i, |f i| ≤ 1) (ht : 0 < t) (hl : t ≤ 2^22*g)
    (he : p*t^2*(Fintype.card V:ℝ) ≤ r) :
    ω (diagonal fun z => Real.exp (2*t*Readout.value f z - r)) ≤ 1 := by
  rw [adjusted,map_smul,smul_eq_mul]
  have hh := H.pressure hω hf (show 0 < 2*t by positivity) (by linarith only [hl])
  have hv := (Real.log_le_iff_le_exp (moment_positive hω f (2*t))).mp
    (show Real.log (moment ω f (2*t)) ≤ r by linarith only [hh,he])
  exact (mul_le_mul_of_nonneg_left hv (Real.exp_pos (-r)).le).trans_eq
    (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

end Impulse

end Reduction

end Kondo
