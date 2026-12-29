module

public import Kondo.QuayLimit
public import Kondo.FixedDisorder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- A vanishing field measures the thermodynamic right derivative if
the field times the linear size diverges. When that derivative is zero
all vanishing nonnegative fields work, even for exact half filling. -/
theorem cube_magnetization_limit (g u T : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (c : ℕ → Bool) (b : ℕ → ℝ) (hb : Filter.Tendsto b Filter.atTop (𝓝 0))
    (hp : ∀ᶠ m in Filter.atTop, 0 ≤ b m) :
    let r := fun m => gibbs (H (ordering _) (cubeJ m) g u - b m • M cubeColor) T (c m)
      (M cubeColor)/(Fintype.card (Cube m):ℝ)
    (∀ h : ℝ, ∀ m : ℕ, |freeBox g u T h (c m) m - freeBulk g u T h| ≤
      (24+4*T)/((4*m+6:ℕ):ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in Filter.atTop,
      r m ∈ Set.Icc 0 (cubeMagnetization g u T + ε)) ∧
    (cubeMagnetization g u T = 0 ∨
      Filter.Tendsto (fun m => ((4*m+6:ℕ):ℝ)*b m) Filter.atTop Filter.atTop →
      Filter.Tendsto r Filter.atTop (𝓝 (cubeMagnetization g u T))) := by
  intro r
  exact ⟨fun h m => Reduction.SectorField.volume hg hu ht h (c m) m,
    fun _ hε => Reduction.SectorField.eventual hg hu ht c hb hp hε,
    Reduction.SectorField.criterion hg hu ht c hb hp⟩

end Kondo
