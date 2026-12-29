module

public import Kondo.SurgeHot

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- Uniform-in-volume high-temperature bounds on both the static and
differential response. No restriction on the real spin profile and no
logarithmic loss in the volume. The upper constant depends on u and T. -/
theorem cube_fixed_u_canonical_high (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2^131) :
    ∃ C : ℝ → ℝ, ∀ T, 0 < T → 1 ≤ C T ∧ ContinuousAt C T ∧
    ∀ g : ℝ, 0 < g → g ≤ 1/2^72 → 2^59*g^2 ≤ T → ∀ (m : ℕ) (c : Bool),
    let n := (Fintype.card (Cube m):ℝ)
    let A := H (ordering _) (cubeJ m) g u
    let ω := gibbs A T c
    let χ := fun f => deriv (fun h : ℝ => gibbs (A-h • M f) T c (M f)) 0
    (∀ j, (∑ i, |zz ω j i|) ≤ 1024*C T) ∧
    n/4/(T+g) ≤ χ cubeColor ∧
    ∀ f : Cube m → ℝ, let s := ∑ i, f i^2
      T*χ f ∈ Set.Icc 0 (ω (M f*M f)) ∧ ω (M f*M f) ≤ 1024*C T*s ∧
      (g ≤ 1/2^128 → 2^62*g^2 ≤ T →
        s/(8*C T) ≤ ω (M f*M f) ∧ s/(8*C T)/(T+2*C T*g) ≤ χ f) := by
  refine ⟨Surge.factor u,fun T ht =>
    ⟨(Surge.majorant hu ht).1,Surge.continuous_factor hu ht,?_⟩⟩
  intro g hg hl hc m c n A ω χ
  have hh := Surge.hot (m := m) hg hl hu hu' ht hc c
  refine ⟨hh,Surge.uniform_rate hg.le hu.le ht c m,?_⟩
  intro f s
  obtain ⟨h₁,h₂⟩ := Surge.cap_rate hg.le hu.le ht c hh f
  exact ⟨h₁,h₂,fun hs he =>
    ⟨Surge.lower hg hs hu hu' ht he c f,Surge.lower_rate hg hs hu hu' ht he c f⟩⟩

end Kondo
