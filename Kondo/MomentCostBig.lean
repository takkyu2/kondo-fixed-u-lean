module

public import Kondo.MomentCostPrice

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

set_option exponentiation.threshold 1024

theorem bulk (hg : 0 < g) (hl : v ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T)
    (hc : v ≤ 1/2^250 ∨ T ≤ v/40) (hh : 0 < h) (hs : h < s)
    (he : (s-h)*v = s*g) :
    s*((freeBulk g u T 0 - freeBulk g u T h)/h) ≤ 0.282*g*v + s^2/(8*T) := by
  rw [bulk_eq hg.le hu ht,bulk_eq hg.le hu ht]
  apply le_of_tendsto (tendsto_const_nhds.mul (((limit_law ht g u 0).sub
    (limit_law ht g u h)).div_const h))
  filter_upwards with m
  have hp (i : Cube m) : cubeColor i ^ 2 = 1 := by
    rw [← sq_abs,Bragg.color_abs,one_pow]
  have hx := finite hg hl hu hu' ht hc hh hs he m cubeColor
  simp only [hp,sum_const,card_univ,nsmul_eq_mul,mul_one] at hx
  have hn := Cubic.volume m
  change s*((Tiling.density g u T 0 m - Tiling.density g u T h m)/h) ≤ _
  unfold Tiling.density Tiling.magnetic
  rw [zero_smul,sub_zero,← sub_div,← mul_div_assoc,← mul_div_assoc]
  apply (div_le_iff₀ hh).mpr
  apply (div_le_iff₀ hn).mpr
  linarith only [hx]

end MomentCost

end Kondo
