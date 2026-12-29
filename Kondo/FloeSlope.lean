module

public import Kondo.FloeRatio

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Real

theorem log_quadratic {c : ℝ} (hc : 0 < c) :
    Tendsto (fun g => Real.log (c*g^2) / Real.log g) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).add
    ((tendsto_const_nhds (x := Real.log c)).div_atBot tendsto_log_nhdsGT_zero)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with g hg h1
  have hp : 0 < g := hg
  have hv := (log_neg hp h1).ne
  rw [Real.log_mul hc.ne' (sq_pos_of_pos hp).ne',Real.log_pow,Nat.cast_ofNat]
  field_simp
  ring

end Chrono

end Reduction

end Kondo
