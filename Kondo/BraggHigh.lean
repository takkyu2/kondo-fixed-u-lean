module

public import Kondo.BraggLimit
public import Kondo.FixedEdge
public import Kondo.SquareCurie
public import Kondo.CubeSign

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

theorem color_abs (i : Cube m) : |cubeColor i| = 1 := by
  nlinarith only [(cube_bip m).1 i,sq_abs (cubeColor i),sq (cubeColor i),abs_nonneg (cubeColor i)]

theorem abs_column (hg : 0 < g) (hu : 0 ≤ u) (ht : 0 < T) (j i : Cube m) :
    |zz (state m g u T) j i| = column (state m g u T) j i := by
  rw [(legal m g u ht).spin_form.2.1]
  have hn : 0 ≤ column (state m g u T) j i := (cube_thermal_sign m g u T hg.le hu ht).2 false i j
  conv_rhs => rw [← abs_of_nonneg hn,column,abs_mul,abs_mul,color_abs,color_abs,one_mul,one_mul]

theorem column_size (m : ℕ) (g u T : ℝ) (j : Cube m) :
    (∑ i, column (state m g u T) j i) =
      (Fintype.card (Cube m):ℝ)*mass (state m g u T) := by
  rw [← column_mean m g u T j,τ]
  have hn := volume m
  field_simp

set_option exponentiation.threshold 1024

variable (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^131)

include hg hl hu hu'

theorem high (hc : 2^59*g^2 ≤ T) (j : Cube m) :
    (∑ i, |zz (state m g u T) j i|) ≤ 1024 := by
  have ht : 0 < T := (show 0 < 2^59*g^2 by positivity).trans_le hc
  by_cases hs : g ≤ 1/2^128
  · apply ((cube_fixed_u_edge g u T hg hs hu hu' hc).2 m _ (ordering_injective _) |>.1 j).trans
    linarith only [(div_le_one ht).mpr hc]
  have h := (cube_curie_bound g u T (.inr ⟨hg,hl,hu,by linarith only [hs,hu'],hc⟩)).2.1
      m cubeColor (fun i => (color_abs i).le) |>.1
  simp only [abs_column hg hu ht,column_size,mass]
  have hn := volume m
  field_simp
  rw [mul_comm _ (1024:ℝ)]
  exact h

end Bragg

end Kondo
