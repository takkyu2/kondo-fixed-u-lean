module

public import Kondo.QuayError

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

variable {b : ℕ → ℝ}

theorem double (hb : Tendsto b atTop (𝓝[>] (0:ℝ))) :
    Tendsto (fun m => 2*b m) atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (tendsto_nhdsWithin_iff.mp hb).1.const_mul 2
  filter_upwards [hb.eventually self_mem_nhdsWithin] with m hm
  exact mul_pos (by norm_num) (show 0 < b m from hm)

theorem limit (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : ℕ → Bool)
    (hb : Tendsto b atTop (𝓝[>] (0:ℝ)))
    (hl : Tendsto (fun m => ((4*m+6:ℕ):ℝ)*b m) atTop atTop) :
    Tendsto (fun m => response g u T (b m) (c m) m) atTop (𝓝 (cubeMagnetization g u T)) := by
  have hl₂ : Tendsto (fun m => ((4*m+6:ℕ):ℝ)*(2*b m)) atTop atTop := by
    simpa only [mul_left_comm (2:ℝ)] using hl.const_mul_atTop (show (0:ℝ)<2 by norm_num)
  have hh := slope_limit hg hu ht c hb hl
  have he := ((slope_limit hg hu ht c (double hb) hl₂).const_mul 2).sub hh
  rw [two_mul,add_sub_cancel_right] at he
  have hq := (hb.eventually self_mem_nhdsWithin).mono
    (fun m hm => trap hg hu ht (h:=b m) hm (c m) m)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh he
    (hq.mono fun _ hx => hx.1) (hq.mono fun _ hx => hx.2)

end SectorField

end Reduction

end Kondo
