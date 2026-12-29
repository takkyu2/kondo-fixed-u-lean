module

public import Kondo.FixedVariance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- Joint weak exchange and increasing volume, with a fixed or varying
repulsion. The finite-box level and the thermodynamic endpoint each
have logarithmic exponent two. No equality of prefactors is assumed. -/
theorem cube_fixed_u_joint (G U : ℕ → ℝ) (c : ℕ → Bool)
    (hg : Filter.Tendsto G Filter.atTop (𝓝 0))
    (hd : ∀ᶠ m in Filter.atTop, 0 < G m ∧ G m ≤ 1/2^72 ∧ 0 ≤ U m ∧ U m ≤ 1/2^253 ∧
      2*10^21 ≤ (m:ℝ)*G m) :
    let b := fun m => (G m)^2/((4*m+6:ℕ):ℝ)
    let R := fun m T =>
      gibbs (H (ordering _) (cubeJ m) (G m) (U m) - b m • M cubeColor) T (c m)
        (M cubeColor)/(Fintype.card (Cube m):ℝ)
    let C := fun m => cubeTc (G m) (U m)
    Filter.Tendsto C Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun m => Real.log (C m)/Real.log (G m)) Filter.atTop (𝓝 2) ∧
    Filter.Tendsto b Filter.atTop (𝓝 0) ∧
    (∀ᶠ m in Filter.atTop, ∀ T : ℝ, 0 < T → T ≤ (G m)^2/160 → 0.00012 ≤ R m T) ∧
    (∀ Θ : ℕ → ℝ, (∀ᶠ m in Filter.atTop, 2^59*(G m)^2 ≤ Θ m) →
      Filter.Tendsto (fun m => R m (Θ m)) Filter.atTop (𝓝 0) ∧
      ∀ (o : ∀ m, Cube m → ℕ), (∀ m, Function.Injective (o m)) →
        ∀ (f : ∀ m, Cube m → ℝ), (∀ m i, |f m i| ≤ 1) →
        Filter.Tendsto (fun m => gibbs (H (o m) (cubeJ m) (G m) (U m)) (Θ m) (c m)
          (M (f m)*M (f m)) / (Fintype.card (Cube m):ℝ)^2) Filter.atTop (𝓝 0)) ∧
    ∃ t : ℕ → ℝ, (∀ᶠ m in Filter.atTop,
      t m ∈ Set.Ioo ((G m)^2/160) (2^59*(G m)^2) ∧ R m (t m) = 0.0001 ∧
        ∀ T : ℝ, t m < T → R m T < 0.0001) ∧
      Filter.Tendsto t Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun m => Real.log (t m)/Real.log (G m)) Filter.atTop (𝓝 2) := by
  intro b R C
  have d : Reduction.SectorField.Regime G U := hd
  obtain ⟨ht,he⟩ := d.endpoint hg
  exact ⟨ht,he,Reduction.SectorField.probe_small hg,d.lower c,
    fun _ hx => ⟨d.upper c hx,d.zero_field hg c hx⟩,d.levels hg c⟩

end Kondo
