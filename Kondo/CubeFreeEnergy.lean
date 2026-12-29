module

public import Kondo.ThermalJoint
public import Kondo.ThermalMixture

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- Joint free energy on the positive-temperature half-plane. The two
one-sided slopes in the staggered field coincide exactly at zero moment. -/
theorem cube_free_energy (g u : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) :
    let F := fun p : ℝ × ℝ => freeBulk g u p.1 p.2
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1} F ∧
    ∀ T : ℝ, 0 < T →
      (∀ h : ℝ, ContinuousAt F (T,h) ∧ freeBulk g u T h = freeBulk g u T (-h)) ∧
      (∀ S : ℝ, 0 < S → ∀ h k : ℝ, |freeBulk g u T h - freeBulk g u S k| ≤
        |T-S| * Real.log 8 + |h-k|/2) ∧
      Filter.Tendsto (slope (freeBulk g u T) 0) (𝓝[<] 0) (𝓝 (cubeMagnetization g u T)) ∧
      Filter.Tendsto (slope (freeBulk g u T) 0) (𝓝[>] 0) (𝓝 (-cubeMagnetization g u T)) ∧
      (∀ a : ℝ, HasDerivAt (freeBulk g u T) a 0 ↔ cubeMagnetization g u T = 0 ∧ a = 0) ∧
      (¬ DifferentiableAt ℝ (freeBulk g u T) 0 ↔ 0 < cubeMagnetization g u T) ∧
      UpperSemicontinuousAt (cubeMagnetization g u) T ∧
      (cubeMagnetization g u T = 0 → ContinuousAt (cubeMagnetization g u) T) := by
  intro F
  refine ⟨Tiling.bulk_concave hg hu,fun T ht =>
    ⟨fun h => ⟨Tiling.bulk_continuous hg hu ht h,Tiling.bulk_even hg hu ht h⟩,
    fun _ hs => Tiling.bulk_change hg hu ht hs,Tiling.left_slope hg hu ht,
    Tiling.right_slope hg hu ht,fun _ => Tiling.two_sided hg hu ht,Tiling.cusp hg hu ht,
    Tiling.magnetic_upper hg hu ht,Tiling.magnetic_continuous hg hu ht⟩⟩

end Kondo
