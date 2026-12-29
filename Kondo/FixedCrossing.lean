module

public import Kondo.FixedEvents

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- A finite-volume temperature extracted entirely from the zero-field
histogram. The test uses a probability level which decreases with volume. -/
theorem cube_fixed_u_crossing (G U : ℕ → ℝ) (c : ℕ → Bool)
    (hg : Tendsto G atTop (𝓝 0))
    (hd : ∀ᶠ m in atTop, 0 < G m ∧ G m ≤ 1/2^72 ∧ 0 ≤ U m ∧ U m ≤ 1/2^253 ∧
      2*10^21 ≤ (m:ℝ)*G m) :
    let n := fun m => (Fintype.card (Cube m):ℝ)
    let P := fun m (T : ℝ) =>
      let A := H (ordering _) (cubeJ m) (G m) (U m)
      gibbs A T (c m) (diagonal fun x => if 0.0199*n m ≤ M cubeColor x x then 1 else 0)
    let r := fun m => 0.000001/(n m+1)
    let t := fun m => sSup {T : ℝ | 0 < T ∧ r m ≤ P m T}
    (∀ᶠ m in atTop, t m ∈ Set.Ioo ((G m)^2/160) (360*(G m)^2) ∧
        P m (t m) = r m ∧ ∀ T, t m < T → P m T < r m) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun m => Real.log (t m)/Real.log (G m)) atTop (𝓝 2) := by
  simp only [Readout.diag_M,Matrix.diagonal_apply_eq]
  exact Measurement.joint (U:=U) hd hg c

end Kondo
