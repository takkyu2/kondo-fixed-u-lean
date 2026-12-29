module

public import Kondo.MeasurementSmall
public import Kondo.MomentCostPrice
public import Kondo.PortWarm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d v : ℝ} {θ : ℕ → ℝ}

open Tiling Reduction.SectorField

set_option exponentiation.threshold 1024

theorem prior (g u T h : ℝ) (m : ℕ) :
    freeBox g u T h false m = Tiling.density g u T h m := by
  simp only [freeBox,Tiling.density,Tiling.magnetic,free,← Warm.partition]

theorem fine_gain (hg : 0 < g) (hl : v ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T)
    (hc : v ≤ 1/2^250 ∨ T ≤ v/40) (hh : 0 < h) (hs : h < s)
    (he : (s-h)*v = s*g) (m : ℕ) :
    s * (Tiling.density g u T 0 m - Tiling.density g u T h m) ≤
      h*(0.282*g*v + s^2/(8*T)) := by
  have hx := MomentCost.finite hg hl hu hu' ht hc hh hs he m cubeColor
  have hp (i : Cube m) : cubeColor i ^ 2 = 1 := by
    rw [← sq_abs,Bragg.color_abs,one_pow]
  simp only [hp,sum_const,card_univ,nsmul_eq_mul,mul_one] at hx
  unfold Tiling.density Tiling.magnetic
  rw [zero_smul,sub_zero,← sub_div,← mul_div_assoc,div_le_iff₀ (Cubic.volume m)]
  linarith only [hx]

theorem loose_gain (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (hc : g/40 ≤ T) (hh : 0 < h) (hh' : h ≤ 2^23*g*T) (m : ℕ) :
    Tiling.density g u T 0 m - Tiling.density g u T h m ≤ 256*h/T*h := by
  by_cases ht : 2^59*g^2 ≤ T
  · exact grand_price hg hl hu hu' ht hh hh' m
  have hu8 : u ≤ g/8 := by
    by_contra! h
    have hv : g < 1/2^250 := by linarith only [h,hu']
    nlinarith only [ht,hc,mul_lt_mul_of_pos_right hv hg]
  have d : Fluctuation.Region g u T := Or.inr
    ⟨hg,hl,hu,hu8,by nlinarith only [hc,mul_le_mul_of_nonneg_right hl hg.le]⟩
  rw [Tiling.density,Tiling.density,← sub_div,div_le_iff₀ (Cubic.volume m)]
  simp only [Tiling.magnetic,zero_smul,sub_zero]
  exact d.field (cube_bip m).1 hh hh'

end Measurement

end Kondo
