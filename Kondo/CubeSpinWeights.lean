module

public import Kondo.MeasurementLast

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- The laws of any spin profile under exact half filling and in the
symmetric grand ensemble dominate one another up to the volume plus one. -/
theorem cube_spin_weights (m : ℕ) (g u T : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (f : Cube m → ℝ) (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let n := (Fintype.card (Cube m):ℝ)
    let A := H (ordering _) (cubeJ m) g u
    let X := diagonal (fun x : Config (Cube m) => w (M f x x))
    let Y := diagonal (fun x : Config (Cube m) => w (-M f x x))
    gibbs A T false X ≤ (n+1)*gibbs A T true X ∧
      gibbs A T true X ≤ (n+1)*gibbs A T false X ∧
      ∀ c, gibbs A T c X = gibbs A T c Y := by
  simp only [Readout.diag_M,Matrix.diagonal_apply_eq]
  have hx := Measurement.sandwich hg hu ht m f hw
  exact ⟨hx.1,hx.2,fun c => Measurement.symmetric _ _ _ _ _ c f w⟩

end Kondo
