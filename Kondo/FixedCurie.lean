module

public import Kondo.InletBulk
public import Kondo.FixedAsymptotics

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- Finite-volume Curie response, uniform over all bounded spatial
profiles. The free-energy estimate is for the thermodynamic limit. -/
theorem cube_fixed_u_curie (g u T : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^131) (hc : 2^82*g^2 ≤ T)
    (h : ℝ) (hh : 0 < h) (hh' : h ≤ 2^23*g*T) :
    (∀ (m : ℕ) (o : Cube m → ℕ), Function.Injective o →
      ∀ f : Cube m → ℝ, (∀ i, |f i| ≤ 1) → ∀ i,
        let A := H o (cubeJ m) g u
        |gibbs (A-h • M f) T false (atSite i locZ) - h*f i/(4*T)| ≤
          h/T*((h + 2^67*g^2)/T)) ∧
    |freeBulk g u T 0 - freeBulk g u T h - h^2/(8*T)| ≤
      h^2/(2*T)*((h + 2^67*g^2)/T) := by
  have d : Reduction.FixedRange g u := ⟨hg,hl,hu,hu'⟩
  have ht : 0 < T := (show 0 < 2^82*g^2 by positivity).trans_le hc
  exact ⟨fun _ _ ho _ hf => Reduction.Curie.expansion d (Reduction.Curie.hot hc) ho ht hf hh hh',
    Reduction.Curie.bulk d (Reduction.Curie.hot hc) ht hh hh'⟩

end Kondo
