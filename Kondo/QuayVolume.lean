module

public import Kondo.QuaySlope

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

/-- The free-energy density estimate is uniform in the applied field. -/
theorem volume_grand (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) (m : ℕ) :
    |Tiling.density g u T h m - freeBulk g u T h| ≤ 24/((4*m+6:ℕ):ℝ) := by
  rw [bulk_eq hg hu ht]
  have he := (tendsto_const_nhds (x:=Tiling.density g u T h m)).sub (limit_law ht g u h)
  have hr := (vanishes 24).const_add (24/((4*m+6:ℕ):ℝ))
  rw [add_zero] at hr
  exact le_of_tendsto_of_tendsto he.abs hr (Eventually.of_forall (Tiling.both ht g u h m))

theorem volume (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) (c : Bool) (m : ℕ) :
    |freeBox g u T h c m - freeBulk g u T h| ≤ (24+4*T)/((4*m+6:ℕ):ℝ) := by
  obtain ⟨ha,hb⟩ := density_le hg hu ht h c m
  have hx := abs_le.mp (volume_grand hg hu ht h m)
  have hp : 0 ≤ 4*T/((4*m+6:ℕ):ℝ) := by positivity
  change |densityQ g u T h c m - _| ≤ _
  rw [abs_le,add_div]
  constructor <;> linarith only [ha,hb,hx.1,hx.2,hp]

end SectorField

end Reduction

end Kondo
