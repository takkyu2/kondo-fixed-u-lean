module

public import Kondo.CubeMagnetizationLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- On the asymptotic interval the Curie and static estimates apply all the
way down to the stated upper bound for the endpoint. -/
theorem cube_fixed_u_edge (g u T : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^128)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^131) (hc : 2^59*g^2 ≤ T) :
    (∀ h : ℝ, 0 < h → h ≤ 2^23*g*T →
      (∀ (m : ℕ) (o : Cube m → ℕ), Function.Injective o → ∀ f : Cube m → ℝ, (∀ i, |f i| ≤ 1) →
        ∀ i, |gibbs (H o (cubeJ m) g u - h • M f) T false (atSite i locZ) - h*f i/(4*T)| ≤
          h/T*((h + 2^59*g^2)/T)) ∧
      |freeBulk g u T 0 - freeBulk g u T h - h^2/(8*T)| ≤
        h^2/(2*T)*((h + 2^59*g^2)/T)) ∧
    ∀ (m : ℕ) (o : Cube m → ℕ), Function.Injective o →
      let ω := gibbs (H o (cubeJ m) g u) T false
      (∀ i, (∑ j, |zz ω i j|) ≤ 1/4 + 2^59*g^2/T) ∧
      ∀ f : Cube m → ℝ, |ω (M f*M f) - (∑ i, f i^2)/4| ≤ 2^59*g^2/T * ∑ i, f i^2 := by
  have d : Reduction.FixedRange g u := ⟨hg,hl.trans (by norm_num),hu,hu'⟩
  have ht : 0 < T := (show 0 < 2^59*g^2 by positivity).trans_le hc
  have e := Reduction.Curie.edge hl hc
  exact ⟨fun _ hh hh' => ⟨fun _ _ ho _ hf => Reduction.Curie.expansion d e ho ht hf hh hh',
    Reduction.Curie.bulk d e ht hh hh'⟩,fun _ _ ho => Reduction.Impulse.balance d e ho ht⟩

end Kondo
