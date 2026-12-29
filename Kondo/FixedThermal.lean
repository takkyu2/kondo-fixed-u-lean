module

public import Kondo.FixedGround

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Bragg

set_option exponentiation.threshold 1024

/-- The temperature may depend on the box. Along every local limit of
symmetric grand-canonical states, the pointwise staggered tail equals the
limit of the finite-volume squared magnetization per site squared. -/
theorem cube_fixed_u_thermal (g u : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (θ : ℕ → ℝ) (ht : ∀ m, 0 < θ m) :
    let ω := fun m => gibbs (H (ordering _) (cubeJ m) g u) (θ m) false
    let localLimit := fun (φ : ℕ → ℕ) (W : (Axis → ℤ) → (Axis → ℤ) → ℝ) =>
      ∀ i j, Tendsto (fun n => zz (ω (φ n)) (cubeMod (φ n) i) (cubeMod (φ n) j))
        atTop (𝓝 (W i j))
    (∃ W φ, StrictMono φ ∧ localLimit φ W) ∧
    ∀ φ W, StrictMono φ → localLimit φ W →
      ∃ b ∈ Set.Icc (0:ℝ) (1/4),
        Tendsto (fun n => ω (φ n) (M cubeColor*M cubeColor) /
          (Fintype.card (Cube (φ n)):ℝ)^2) atTop (𝓝 b) ∧
        (∀ i, Tendsto (fun j => cubeSign i*cubeSign j*W i j) cofinite (𝓝 b)) ∧
        ((∀ᶠ n in atTop, θ (φ n) ≤ g^2/160) → 0.0004 ≤ b) ∧
        ((∀ᶠ n in atTop, 2^59*g^2 ≤ θ (φ n)) → b = 0 ∧
          ∀ i, Summable (fun j => |W i j|) ∧ ∑' j, |W i j| ≤ 1024) := by
  intro ω localLimit
  have hw : ∀ m, State (ω m) := fun m => legal m g u (ht m)
  refine ⟨Bragg.extract ω hw,?_⟩
  intro φ W hφ hloc
  obtain ⟨b,hb,hlim,ho⟩ := (Rows.all hg hl hu hu' θ ht).limit hφ hw hloc
  refine ⟨b,hb,hlim,ho,?_,?_⟩
  · intro hc
    apply ge_of_tendsto hlim
    filter_upwards [hφ.tendsto_atTop.eventually
      (cube_fixed_u_window u hu hu' g ⟨hg,hl⟩).1,hc] with n hn ht'
    exact hn _ (ht _) ht'
  intro hh
  have hs := Local.summable hφ (show Local ω φ W from hloc)
    (hh.mono fun n hn => high hg hl hu (hu'.trans (by norm_num)) hn)
  exact ⟨ho.zero (hs 0).1,hs⟩

end Kondo
