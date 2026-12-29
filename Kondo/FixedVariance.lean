module

public import Kondo.SoundChoice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- A zero-field bound for both ensembles at the same upper temperature
threshold as the two-sided theorem, throughout the asymptotic regime. -/
theorem cube_fixed_u_variance (g u T : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^128)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^131) (hc : 2^59*g^2 ≤ T)
    (m : ℕ) (o : Cube m → ℕ) (ho : Function.Injective o) (c : Bool)
    (f : Cube m → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    let N := (Fintype.card (Cube m):ℝ)
    let r := 1+Real.log (N+1)
    let ω := gibbs (H o (cubeJ m) g u) T c
    ω (M f*M f) ≤ max (15.012*N*r) (6*r^2/(2^22*g)^2) ∧
      (10^64 ≤ m → 2*10^21 ≤ (m:ℝ)*g → ω (M f*M f) ≤ 15.012*N*r) := by
  intro N r ω
  have d : Reduction.FixedRange g u := ⟨hg,hl.trans (by norm_num),hu,hu'⟩
  refine ⟨Reduction.SectorField.hot_all d hl hc ho c hf,fun hm he => ?_⟩
  exact (show Reduction.SectorField.Large m g from ⟨hm,he⟩).zero_field hg hl hu hu' hc ho c hf

end Kondo
