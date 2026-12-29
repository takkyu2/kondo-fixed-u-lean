module

public import Kondo.CubeMagneticTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- For all nonnegative couplings, the magnetic transition defined
by a derivative of the limiting pressure is exactly the transition
defined by zero-field measurements with subexponential probability. -/
theorem cube_zero_field (g u : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (c : ℕ → Bool) :
    let n := fun m => (Fintype.card (Cube m):ℝ)
    let P := fun (T : ℝ) m (a : ℝ) =>
      let A := H (ordering _) (cubeJ m) g u
      gibbs A T (c m) (diagonal fun x => if a*n m ≤ M cubeColor x x then 1 else 0)
    let S := {T : ℝ | 0 < T ∧ ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r →
      ∀ᶠ m in atTop, Real.exp (-r*n m) ≤ P T m a}
    S = {T : ℝ | 0 < T ∧ 0 < cubeMagnetization g u T} ∧ sSup S = cubeTc g u := by
  intro n P S
  suffices he : S = {T : ℝ | 0 < T ∧ 0 < cubeMagnetization g u T} from
    ⟨he,congrArg sSup he⟩
  ext T
  apply and_congr_right
  intro ht
  exact (cube_magnetic_tail g u T hg hu ht (fun _ => T) tendsto_const_nhds c).2.2.2.2.symm

end Kondo
