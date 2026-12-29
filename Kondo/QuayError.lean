module

public import Kondo.QuayVolume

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

def rightSlope (g u T h : ℝ) :=
  (freeBulk g u T 0 - freeBulk g u T h)/h

theorem slope_error (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hh : 0 < h)
    (c : Bool) (m : ℕ) :
    |slope g u T h c m - rightSlope g u T h| ≤
      (48+8*T)/(((4*m+6:ℕ):ℝ)*h) := by
  have h₀ := abs_le.mp (volume hg hu ht 0 c m)
  have h₁ := abs_le.mp (volume hg hu ht h c m)
  rw [slope,rightSlope,← sub_div,abs_div,abs_of_pos hh,← div_div,div_le_div_iff_of_pos_right hh]
  rw [show 48+8*T = (24+4*T)+(24+4*T) by ring,add_div,abs_le]
  constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2]

variable {b : ℕ → ℝ}

theorem slope_limit (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : ℕ → Bool)
    (hb : Tendsto b atTop (𝓝[>] (0:ℝ)))
    (hl : Tendsto (fun m => ((4*m+6:ℕ):ℝ)*b m) atTop atTop) :
    Tendsto (fun m => slope g u T (b m) (c m) m) atTop (𝓝 (cubeMagnetization g u T)) := by
  have hf : Tendsto (fun m => rightSlope g u T (b m)) atTop (𝓝 (cubeMagnetization g u T)) :=
    (derivative hg hu ht).comp hb
  have hr := (tendsto_const_nhds (x:=48+8*T)).div_atTop hl
  have hz := hf.sub hr
  have hx := hf.add hr
  rw [sub_zero] at hz
  rw [add_zero] at hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hz hx ?_ ?_
  · filter_upwards [hb.eventually self_mem_nhdsWithin] with m hm
    have he := (abs_le.mp (slope_error hg hu ht (h:=b m) hm (c m) m)).1
    linarith only [he]
  filter_upwards [hb.eventually self_mem_nhdsWithin] with m hm
  exact sub_le_iff_le_add'.mp (abs_le.mp (slope_error hg hu ht (h:=b m) hm (c m) m)).2

end SectorField

end Reduction

end Kondo
