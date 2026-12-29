module

public import Kondo.NeelBorder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- The limiting lower and upper structure factors are both attained
as infinite-distance correlations in local limits. -/
theorem cube_fixed_u_tails (g u T : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) :
    let ω := fun m => gibbs (H (ordering _) (cubeJ m) g u) T false
    let b := fun m => ω m (M cubeColor*M cubeColor)/(Fintype.card (Cube m):ℝ)^2
    let S := {z : ℝ | ∃ (φ : ℕ → ℕ) (W : (Axis → ℤ) → (Axis → ℤ) → ℝ),
      StrictMono φ ∧ (∀ i j, Tendsto (fun n => zz (ω (φ n)) (cubeMod (φ n) i) (cubeMod (φ n) j))
        atTop (𝓝 (W i j))) ∧
      ∀ i, Tendsto (fun j => cubeSign i*cubeSign j*W i j) cofinite (𝓝 z)}
    IsLeast S (liminf b atTop) ∧ IsGreatest S (limsup b atTop) ∧
      S ⊆ Set.Icc 0 (cubeMagnetization g u T ^ 2) ∧ (T ≤ g^2/160 → 0.0004 ≤ liminf b atTop) := by
  intro ω b S
  obtain ⟨h₁,h₂⟩ := CubicTail.extremes (Bragg.Rows.all hg hl hu hu' (fun _ => T) (fun _ => ht))
    (fun m => Bragg.legal m g u ht)
  obtain ⟨hn,_,hc,hx⟩ := CubicTail.laws hg hl hu hu' ht
  exact ⟨h₁,h₂,fun _ hz => ⟨hn.trans (h₁.2 hz),(h₂.2 hz).trans hc⟩,hx⟩

end Kondo
