module

public import Kondo.EstuaryResponse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- Spin response on the cubic tori at fixed repulsion. The error in the
exchange term is uniform in volume and in the indicated temperature interval. -/
theorem cube_fixed_u_mixed (m : ℕ) (o : Cube m → ℕ) (ho : Function.Injective o)
    (g u T : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^250) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (ht : 0 < T) :
    let A := H o (cubeJ m) g u
    let ω := gibbs A T false
    (∀ i j, |crossed ω i j| ≤ 0.094*g) ∧
    (∀ f, dirichlet A ω (M f) ≤ 0.094*g^2*∑ i, f i^2) ∧
    (T ≤ 1/2^180 → ∀ i j, |crossed ω i j +
      g*leading (cubeJ m) cubeColor (fun y => zz ω y j) (g/20) i| ≤ g/2^76) := by
  refine ⟨(fixed_control ho hg hl ⟨hu,hu'⟩ ht).diag,
    fixed_slow ho hg hl ⟨hu,hu'⟩ ht,fun hs => ?_⟩
  exact (fixed_mixed ho hg hl ⟨hu,hu'⟩ ht hs).2.2

end Kondo
