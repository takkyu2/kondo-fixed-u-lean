module

public import Kondo.FixedWindow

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

variable {u g T : ℝ}

set_option exponentiation.threshold 2048

theorem fixed_eventual (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), 0 < g ∧ cubeTc g u ∈ Set.Icc (g^2/160) (2^59*g^2) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2^72 by positivity))] with g hg h
  exact ⟨hg,(cube_fixed_u_window u hu hu' g ⟨hg,le_of_lt h⟩).2.2.2⟩

theorem fixed_theta (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    Asymptotics.IsTheta (𝓝[>] (0:ℝ)) (fun g => cubeTc g u) (fun g => g^2) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound (2^59) ?_
    filter_upwards [fixed_eventual hu hu'] with g h
    have hn : 0 ≤ cubeTc g u := le_trans (by positivity) h.2.1
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,abs_of_nonneg (sq_nonneg _)]
    exact h.2.2
  refine Asymptotics.IsBigO.of_bound 160 ?_
  filter_upwards [fixed_eventual hu hu'] with g h
  have hn : 0 ≤ cubeTc g u := le_trans (by positivity) h.2.1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,abs_of_nonneg (sq_nonneg _)]
  linarith only [h.2.1]

end Chrono

end Reduction

end Kondo
