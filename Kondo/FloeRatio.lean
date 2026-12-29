module

public import Kondo.FloeBounds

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

variable {u : ℝ}

theorem fixed_ratio (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    let r := fun g => cubeTc g u / g^2
    1/160 ≤ liminf r (𝓝[>] 0) ∧ liminf r (𝓝[>] 0) ≤ limsup r (𝓝[>] 0) ∧
    limsup r (𝓝[>] 0) ≤ 2^59 := by
  intro r
  have h₁ : ∀ᶠ g in 𝓝[>] (0:ℝ), 1/160 ≤ r g := by
    filter_upwards [fixed_eventual hu hu'] with g h
    exact (le_div_iff₀ (sq_pos_of_pos h.1)).mpr (by linarith only [h.2.1])
  have h₂ : ∀ᶠ g in 𝓝[>] (0:ℝ), r g ≤ 2^59 := by
    filter_upwards [fixed_eventual hu hu'] with g h
    exact (div_le_iff₀ (sq_pos_of_pos h.1)).mpr h.2.2
  have hl := isBoundedUnder_of_eventually_ge h₁
  have hh := isBoundedUnder_of_eventually_le h₂
  exact ⟨le_liminf_of_le hh.isCoboundedUnder_ge h₁,liminf_le_limsup hh hl,
    limsup_le_of_le hl.isCoboundedUnder_le h₂⟩

end Chrono

end Reduction

end Kondo
