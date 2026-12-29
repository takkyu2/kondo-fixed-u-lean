module

public import Kondo.ShoreNear

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- Absolute summability of each row of localized spin correlations.
The estimate for real profiles has no bound on the individual coefficients. -/
theorem cube_fixed_u_static (m : ℕ) (o : Cube m → ℕ) (ho : Function.Injective o)
    (g u T : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^131)
    (hc : 2^82*g^2 ≤ T) :
    let ω := gibbs (H o (cubeJ m) g u) T false
    (∀ i, (∑ j, |zz ω i j|) ≤ 1/4 + 2^67*g^2/T) ∧
    ∀ f : Cube m → ℝ, |ω (M f*M f) - (∑ i, f i^2)/4| ≤ 2^67*g^2/T * ∑ i, f i^2 := by
  have d : Reduction.FixedRange g u := ⟨hg,hl,hu,hu'⟩
  have ht : 0 < T := (show 0 < 2^82*g^2 by positivity).trans_le hc
  exact Reduction.Impulse.balance d (Reduction.Curie.hot hc) ho ht

end Kondo
