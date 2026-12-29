module

public import Kondo.MeasurementIdentify

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- Zero-field probabilities alone locate the spontaneous magnetic
moment in either ensemble. No rate is asserted at the endpoint. -/
theorem cube_magnetic_tail (g u T : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (θ : ℕ → ℝ) (hl : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool) :
    let n := fun m => (Fintype.card (Cube m):ℝ)
    let P := fun m (a : ℝ) =>
      let A := H (ordering _) (cubeJ m) g u
      gibbs A (θ m) (c m) (diagonal fun x => if a*n m ≤ M cubeColor x x then 1 else 0)
    let R := fun a : ℝ => ∀ r : ℝ, 0 < r →
      ∀ᶠ m in atTop, Real.exp (-r*n m) ≤ P m a
    (∀ m a, 0 < θ m → P m a ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ a : ℝ, 0 ≤ a → a < cubeMagnetization g u T → R a) ∧
    (∀ a : ℝ, cubeMagnetization g u T < a → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ m in atTop, P m a ≤ Real.exp (-r*n m)) ∧
    IsLUB {a : ℝ | a = 0 ∨ (0 < a ∧ R a)} (cubeMagnetization g u T) ∧
    (0 < cubeMagnetization g u T ↔ ∃ a : ℝ, 0 < a ∧ R a) := by
  simp only [Readout.diag_M,Matrix.diagonal_apply_eq]
  exact ⟨fun m a hm => Measurement.probability hg hu hm a (c m) m,
    fun _ ha hx _ => Measurement.present hg hu ht hl c ha hx,
    fun _ ha => Measurement.suppressed hg hu ht hl c ha,
    Measurement.sharp hg hu ht hl c,Measurement.positive hg hu ht hl c⟩

end Kondo
