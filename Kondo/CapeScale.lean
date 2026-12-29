module

public import Kondo.FixedStatic
public import Kondo.SquareCurie
public import Kondo.GroundScalar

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

/-- Twice the hyperbolic tangent at half the source. -/
def amplitude (t : ℝ) := 2*(Real.exp t-1)/(Real.exp t+1)
def center (t : ℝ) := Real.exp (-t/2)*(Real.exp t+1)/2

theorem amplitude_neg (t : ℝ) : amplitude (-t) = -amplitude t := by
  unfold amplitude
  rw [Real.exp_neg]
  have := Real.exp_pos t
  field_simp
  ring

theorem amplitude_pos (ht : 0 ≤ t) : |amplitude t| ≤ t := by
  have he := sub_nonneg.mpr (Real.one_le_exp ht)
  rw [amplitude,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (Pulse.exp_gap ht)

theorem amplitude_abs (t : ℝ) : |amplitude t| ≤ |t| := by
  rcases le_total 0 t with ht|ht
  · simpa only [abs_of_nonneg ht] using amplitude_pos ht
  simpa only [amplitude_neg,abs_neg,abs_of_nonpos ht] using amplitude_pos (neg_nonneg.mpr ht)

theorem combination (t : ℝ) (hx : x = 1/2 ∨ x = -(1/2)) :
    Real.exp (t*x) = center t * (1 + amplitude t*x) := by
  have hp := Real.exp_pos t
  rcases hx with rfl|rfl
  · rw [show t*(1/2) = -t/2+t by ring,Real.exp_add]
    unfold amplitude center
    field_simp
    ring
  rw [show t* -(1/2) = -t/2 by ring]
  unfold amplitude center
  field_simp
  ring

end Impulse

end Reduction

end Kondo
