module

public import Kondo.FloeLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- The endpoint has weak-exchange exponent two. The statement allows
distinct lower and upper limiting ratios to the square of the coupling. -/
theorem cube_fixed_u_asymptotics (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    let r := fun g => cubeTc g u / g^2
    Asymptotics.IsTheta (𝓝[>] (0:ℝ)) (fun g => cubeTc g u) (fun g => g^2) ∧
    Filter.Tendsto (fun g => cubeTc g u) (𝓝[>] 0) (𝓝 0) ∧
    Filter.Tendsto (fun g => Real.log (cubeTc g u) / Real.log g) (𝓝[>] 0) (𝓝 2) ∧
    1/160 ≤ Filter.liminf r (𝓝[>] 0) ∧
    Filter.liminf r (𝓝[>] 0) ≤ Filter.limsup r (𝓝[>] 0) ∧
    Filter.limsup r (𝓝[>] 0) ≤ 2^59 := by
  exact ⟨fixed_theta hu hu',(cube_fixed_u_upper u hu (hu'.trans (by norm_num))).2,
    fixed_exponent hu hu',fixed_ratio hu hu'⟩

end Kondo
