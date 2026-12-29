module

public import Kondo.CapeCut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- Arbitrary bounded profiles in the grand and exact half-filled ensembles.
The threshold for the extensive logarithmic bound depends only on g. -/
theorem cube_fixed_u_disorder (g u : ℝ) (hg : 0 < g)
    (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^131) :
    (∀ (m : ℕ) (o : Cube m → ℕ), Function.Injective o → ∀ T : ℝ, 2^82*g^2 ≤ T →
      ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
        let n := (Fintype.card (Cube m):ℝ)
        let r := 1+Real.log (n+1)
        gibbs (H o (cubeJ m) g u) T c (M f*M f) ≤ max (3.012*n*r) (6*r^2/(2^22*g)^2)) ∧
    (∀ᶠ m : ℕ in Filter.atTop, ∀ (o : Cube m → ℕ), Function.Injective o →
      ∀ T : ℝ, 2^82*g^2 ≤ T → ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
        let n := (Fintype.card (Cube m):ℝ)
        gibbs (H o (cubeJ m) g u) T c (M f*M f) ≤ 3.012*n*(1+Real.log (n+1))) ∧
    ∀ o : ∀ m, Cube m → ℕ, (∀ m, Function.Injective (o m)) →
      ∀ T : ℕ → ℝ, (∀ m, 2^82*g^2 ≤ T m) →
      ∀ (c : ℕ → Bool) (f : ∀ m, Cube m → ℝ), (∀ m i, |f m i| ≤ 1) →
        Filter.Tendsto (fun m => gibbs (H (o m) (cubeJ m) g u) (T m) (c m)
          (M (f m)*M (f m)) / (Fintype.card (Cube m):ℝ)^2) Filter.atTop (𝓝 0) := by
  have d : Reduction.FixedRange g u := ⟨hg,hl,hu,hu'⟩
  exact ⟨fun _ _ ho _ hc c _ hf => Reduction.Impulse.canonical d hc ho c hf,
    Reduction.Impulse.eventual d,Reduction.Impulse.limit d⟩

end Kondo
