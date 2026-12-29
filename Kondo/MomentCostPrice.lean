module

public import Kondo.MomentCostBlend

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

set_option exponentiation.threshold 1024

theorem ramp (hgv : g ≤ v) (hv : 0 < v) (hl : v ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T)
    (hc : v ≤ 1/2^250 ∨ T ≤ v/40) (m : ℕ) :
    free (H (ordering _) (cubeJ m) g u) T - free (H (ordering _) (cubeJ m) v u) T ≤
      (v-g)*(0.282*v)*(Fintype.card (Cube m):ℝ) := by
  have hx := mul_le_mul_of_nonneg_left (exchange_cost hv hl hu hu' ht hc m) (sub_nonneg.mpr hgv)
  have hy := tangent (H_trans (ordering _) (cubeJ m) v u cube_symm)
    (H_trans (ordering _) _ g u cube_symm) ht
  rw [difference,map_smul,smul_eq_mul] at hy
  linarith only [hx,hy]

theorem finite (hg : 0 < g) (hl : v ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T)
    (hc : v ≤ 1/2^250 ∨ T ≤ v/40) (hh : 0 < h) (hs : h < s)
    (he : (s-h)*v = s*g) (m : ℕ) (f : Cube m → ℝ) :
    let A := H (ordering _) (cubeJ m) g u
    s*(free A T - free (A - h • M f) T) ≤
      h*(0.282*g*v*(Fintype.card (Cube m):ℝ) + s^2/(8*T)*∑ i, f i^2) := by
  intro A
  have hgv : g ≤ v := le_of_mul_le_mul_left (by nlinarith only [he,mul_pos hg hh])
    (sub_pos.mpr hs)
  have h1 := ramp hgv (hg.trans_le hgv) hl hu hu' ht hc m
  have h2 := zero_slope (ordering _) (cube_symm (m:=m)) g u ht
  have h3 := field_gain (ordering _) cube_symm u s ht f
  have h4 := blend (ordering _) cube_symm u f ht hh hs he
  have hx : (s-h)*((v-g)*(0.282*v)*(Fintype.card (Cube m):ℝ)) =
      h*(0.282*g*v*(Fintype.card (Cube m):ℝ)) := by
    linear_combination (0.282*v*(Fintype.card (Cube m):ℝ)) * he
  dsimp only [A]
  linarith only [h4,hx,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs.le),
    mul_le_mul_of_nonneg_left h2 hh.le,mul_le_mul_of_nonneg_left h3 hh.le]

end MomentCost

end Kondo
