module

public import Kondo.CubeZeroField
public import Kondo.MeasurementConverge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- Recovery from the moment generating function of the zero-field
measurement. The finite-volume comparison includes both ensembles. -/
theorem cube_moment_limit (g u T : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (c : ℕ → Bool) :
    let n := fun m => (Fintype.card (Cube m):ℝ)
    let Y := fun m (h : ℝ) =>
      let A := H (ordering _) (cubeJ m) g u
      gibbs A T (c m) (diagonal fun x => Real.exp ((h/T)*M cubeColor x x))
    let D := fun m h => T*Real.log (Y m h)/n m/h
    (∀ m (h : ℝ), 0 < h → h ≤ 2*T →
      let S := (freeBox g u T 0 (c m) m - freeBox g u T h (c m) m)/h
      0 < Y m h ∧ D m h ∈ Set.Icc S (S + g*h/(4*T^2))) ∧
    ∀ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) →
      (cubeMagnetization g u T = 0 ∨
        Tendsto (fun m => ((4*m+6:ℕ):ℝ)*h m) atTop atTop) →
      Tendsto (fun m => D m (h m)) atTop (𝓝 (cubeMagnetization g u T)) := by
  have he (h : ℝ) : h/T = 2*(h/(2*T)) := by ring
  simp only [Readout.diag_M,Matrix.diagonal_apply_eq,he]
  refine ⟨?_,fun _ hh hl => Measurement.converge hg hu ht c hh hl⟩
  intro m h hh hl
  have hs : h/(2*T) ≤ 1 := (div_le_one (by positivity)).mpr hl
  have hy := (Measurement.bounds hg hu ht (by positivity) hs (c m) m).1
  exact ⟨(Real.exp_pos _).trans_le hy,Measurement.estimate hg hu ht hh hl (c m) m⟩

end Kondo
