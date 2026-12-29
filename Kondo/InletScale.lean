module

public import Kondo.InletTilt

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

variable {q s g T h b η x : ℝ}

set_option exponentiation.threshold 2048

theorem tilt_price (hg : 0 < g) (hs : 0 < s) (ht : 0 < T)
    (hT : 2^23*g*s ≤ T) : 1/T*(s*T/64 + 3*g*(2^15*s^2)) ≤ s/32 := by
  rw [one_div,inv_mul_le_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_right hT hs.le,mul_pos hg (sq_pos_of_pos hs)]

theorem tilt_small (hg : 0 < g) (ht : 0 < T) (hx : 2^30*g ≤ s)
    (hh : h ≤ 2^23*g*T) : h/2 ≤ s*T/64 := by
  linarith only [hh,mul_le_mul_of_nonneg_right hx ht.le,mul_pos hg ht]

def coefficient (q s : ℝ) := 2^15*spinScale q s + 2*(2^22/q)

theorem coefficient_eq (q s : ℝ) : activeFee q s = spinScale q s*coefficient q s := by
  unfold activeFee coefficient
  ring

theorem quiet_le (hs : 0 < s) (hu : s ≤ 1) (hq : 0 < q) : quiet q s ≤ coefficient q s := by
  unfold quiet coefficient
  linarith only [mul_le_mul_of_nonneg_left ((spinScale_le (q:=q) hs hu).trans hu)
    (spinScale_pos (q:=q) hs).le,show (0:ℝ) < 2^22/q by positivity]

theorem coefficient_cap (hq : 0 < q) (hh : spinScale q s ≤ 2^46*g)
    (he : g*q = 1/2^30) : coefficient q s ≤ (2^61+2^53)*g := by
  have hd : 2^22/q = 2^52*g := by
    rw [div_eq_iff hq.ne']
    linarith only [he]
  unfold coefficient
  rw [hd]
  linarith only [hh]

end Curie

end Reduction

end Kondo
