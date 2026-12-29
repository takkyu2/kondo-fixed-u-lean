module

public import Kondo.InletPrecision

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

variable {q s g T h b η x κ : ℝ}

set_option exponentiation.threshold 2048

theorem tilt_loss (hc : Accuracy g T κ) (hg : 0 < g) (hs : 0 < s) (hu : s ≤ 1) (ht : 0 < T)
    (hq : 0 < q) (hh : spinScale q s ≤ 2^46*g) (ha : s ≤ 2^50*g) (he : g*q = 1/2^30) (h : ℝ) :
    loss (1/T) (spinScale q s*T/64) (h/2) g q s ≤ spinScale q s/16 * (h + κ*g^2) := by
  have hp := spinScale_pos (q:=q) hs
  rw [loss,coefficient_eq,show spinScale q s*T/64*(2*(1/T*shift (h/2) g q s)) =
    spinScale q s/32 * shift (h/2) g q s by field_simp;ring,shift]
  have h₁ := mul_le_mul_of_nonneg_left (hc.cost hg hq he hh ha) (mul_pos hg hp).le
  have h₂ := mul_le_mul_of_nonneg_left (quiet_le hs hu hq) (mul_pos hg hp).le
  have hk := hc.pos
  linarith only [h₁,h₂,show 0 < κ*g^2*spinScale q s by positivity]

theorem tilt_cancel (hs : 0 < s) (ht : 0 < T) (hh : 0 < h)
    (h₁ : |s*T/64/(h/2)*x - s*T/64*(1/T)*η| ≤ 1/T*(s/16*(h + κ*g^2))) :
    |x/2 - h*η/(4*T)| ≤ h/T*((h + κ*g^2)/T) := by
  apply le_of_mul_le_mul_left _ (show 0 < s*T/(16*h) by positivity)
  rw [← abs_of_pos (show 0 < s*T/(16*h) by positivity),← abs_mul,
    abs_of_pos (show 0 < s*T/(16*h) by positivity)]
  convert h₁ using 1
  · congr 1
    field_simp
    ring
  field_simp

end Curie

end Reduction

end Kondo
