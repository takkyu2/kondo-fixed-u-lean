module

public import Kondo.PortWarm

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

theorem gain (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (hc : 2^59*g^2 ≤ T) (hh : 0 < h) (hh' : h ≤ 2^23*g*T) (c : Bool) (m : ℕ) :
    freeBox g u T 0 c m - freeBox g u T h c m ≤
      256*h/T*h + 4*T/((4*m+6:ℕ):ℝ)^2 := by
  have ht := lt_of_lt_of_le (by positivity) hc
  have ha := (OrderingField.side (ordering_injective _) cube_symm (cube_bip m) hg.le hu ht 0 c).2
  have hb := (density_le hg.le hu ht h c m).1
  have h₀ : densityQ g u T 0 c m ≤ Tiling.density g u T 0 m + 4*T/((4*m+6:ℕ):ℝ)^2 := by
    apply (div_le_div_of_nonneg_right ha (Cubic.volume m).le).trans
    rw [add_div]
    apply add_le_add_right
    have he := log_price m
    rw [Cubic.volume_eq] at he ⊢
    field_simp
    linarith only [he]
  change densityQ g u T 0 c m - densityQ g u T h c m ≤ _
  linarith only [h₀,hb,grand_price hg hl hu hu' hc hh hh' m]

end SectorField

end Reduction

end Kondo
