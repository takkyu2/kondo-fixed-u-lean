module

public import Kondo.HarborBoundary

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- In either ensemble every local limit at a positive limiting temperature
has a pointwise staggered tail. The tail is the limiting structure factor
along that same sequence. Both extremal tails occur. -/
theorem cube_thermal_tails (u : ℝ) (hu : 0 < u) :
    ∃ C : ℝ → ℝ, ∀ T, 0 < T → 1 ≤ C T ∧ ContinuousAt C T ∧
    ∀ g : ℝ, 0 < g → 3*g/4+u/2 ≤ 1 → ∀ θ : ℕ → ℝ,
    (∀ m, 0 < θ m) → Tendsto θ atTop (𝓝 T) → ∀ c : ℕ → Bool,
    let ω := fun m => gibbs (H (ordering _) (cubeJ m) g u) (θ m) (c m)
    let x := fun m => ω m (M cubeColor*M cubeColor)/(Fintype.card (Cube m):ℝ)^2
    let localLimit := fun (φ : ℕ → ℕ) (W : (Axis → ℤ) → (Axis → ℤ) → ℝ) =>
      ∀ i j, Tendsto (fun n => zz (ω (φ n)) (cubeMod (φ n) i) (cubeMod (φ n) j))
        atTop (𝓝 (W i j))
    let tail := fun (W : (Axis → ℤ) → (Axis → ℤ) → ℝ) (b : ℝ) =>
      ∀ i, Tendsto (fun j => cubeSign i*cubeSign j*W i j) cofinite (𝓝 b)
    let S := {b : ℝ | ∃ φ W, StrictMono φ ∧ localLimit φ W ∧ tail W b}
    IsLeast S (liminf x atTop) ∧ IsGreatest S (limsup x atTop) ∧
    ∀ φ W, StrictMono φ → localLimit φ W →
      ∃ b ∈ Set.Icc 0 (cubeMagnetization g u T ^ 2),
        Tendsto (fun n => x (φ n)) atTop (𝓝 b) ∧ tail W b ∧
        (g ≤ 1/2^72 → u ≤ 1/2^253 → (∀ᶠ n in atTop, θ (φ n) ≤ g^2/160) →
          0.0004 ≤ C T*b) ∧
        (g ≤ 1/2^72 → u ≤ 1/2^131 → (∀ᶠ n in atTop, 2^59*g^2 ≤ θ (φ n)) →
          b = 0 ∧ ∀ i, Summable (fun j => |W i j|) ∧ ∑' j, |W i j| ≤ 1024*C T) := by
  refine ⟨Surge.factor u,fun T ht =>
    ⟨(Surge.majorant hu ht).1,Surge.continuous_factor hu ht,?_⟩⟩
  intro g hg hc θ hv hθ c ω x localLimit tail S
  have hw : ∀ m, State (ω m) := fun m => Measurement.active hg.le hu.le (hv m) (c m) m
  have hr : Bragg.Rows ω := Harbor.rows hg hu hc ht hv hθ c
  obtain ⟨h₁,h₂⟩ := CubicTail.extremes hr hw
  refine ⟨h₁,h₂,?_⟩
  intro φ W hφ hW
  have hL : Bragg.Local ω φ W := hW
  obtain ⟨b,hb,hx,ho⟩ := hr.limit hφ hw hL
  refine ⟨b,⟨hb.1,Harbor.ceiling (e:=c) hg.le hu.le ht hθ hφ hx⟩,hx,ho,
    Harbor.floor (e:=c) hg hu ht hθ hφ hv hx,?_⟩
  intro hl hu' hT
  have hh := (((Surge.continuous_factor hu ht).tendsto.comp hθ).comp
    hφ.tendsto_atTop).const_mul 1024
  have hs := Harbor.summable hφ hL hh
    (hT.mono fun n hn => Surge.hot hg hl hu hu' (hv (φ n)) hn (c (φ n)))
  exact ⟨Bragg.Order.zero ho (hs 0).1,hs⟩

end Kondo
