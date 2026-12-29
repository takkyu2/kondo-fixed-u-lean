module

public import Kondo.CubeSpinWeights

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- Quantitative bounds on zero-field measurement probabilities.
The lower bound in the cold window decays at most polynomially.
The exponential estimate applies to a prescribed, nonzero amplitude. -/
theorem cube_fixed_u_events (m : ℕ) (g u T : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^73)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) (c : Bool) :
    let n := (Fintype.card (Cube m):ℝ)
    let A := H (ordering _) (cubeJ m) g u
    let P := fun a : ℝ => gibbs A T c
      (diagonal fun x => if a*n ≤ M cubeColor x x then 1 else 0)
    (10^64 ≤ m → 2*10^21 ≤ (m:ℝ)*g → T ≤ g^2/160 →
      ∀ a : ℝ, 2*(0.0004-a^2)/(n+1) ≤ P a) ∧
    (360*g^2 ≤ T → P 0.0199 ≤ (n+1)*Real.exp (-(g/10^6)*n)) := by
  simp only [Readout.diag_M,Matrix.diagonal_apply_eq]
  refine ⟨fun hm he hc a => ?_,fun hc => Measurement.hot hg hl hu hu' hc m c⟩
  apply (div_le_iff₀' (by positivity)).mpr
  exact Measurement.cold ⟨hm,he⟩ hg (hl.trans (by norm_num)) hu hu' ht hc a c

end Kondo
