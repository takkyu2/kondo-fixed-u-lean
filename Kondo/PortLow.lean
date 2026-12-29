module

public import Kondo.PortCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace SectorField

open Tiling OrderingField

variable {m : ℕ} {g u T h s : ℝ} {c : Bool}

set_option exponentiation.threshold 650

theorem Large.ordered (hB : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) (ht' : T ≤ g^2/160)
    (hh : 2^12*g^2/((4*m+6:ℕ):ℝ)^2 ≤ h) (c : Bool) :
    0.00012 ≤ response g u T h c m := by
  have hp := lt_of_lt_of_le (by positivity) hh
  refine le_trans ?_ (trap hg.le hu ht hp c m).1
  rw [slope,le_div_iff₀ hp]
  simp only [freeBox,zero_smul,sub_zero,← sub_div]
  exact quote (ordering_injective _) cube_symm (cube_bip m) hg.le hu ht hp c
    (hB.square hg hl hu hu' ht ht') (hB.afford hg ht ht' hh)

theorem Large.range (hB : Large m g) (hg : 0 < g) :
    2^12*g^2/((4*m+6:ℕ):ℝ)^2 ≤ g^2/((4*m+6:ℕ):ℝ) := by
  have he : 2^12 ≤ ((4*m+6:ℕ):ℝ) := by linarith only [hB.length]
  field_simp
  exact he

end SectorField

end Reduction

end Kondo
