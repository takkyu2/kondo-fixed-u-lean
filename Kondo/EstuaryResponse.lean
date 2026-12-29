module

public import Kondo.EstuaryPoint

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

variable {m : ℕ} {g v u T s t d : ℝ} {E : Levels (oneBody (cubeJ m))}
  {o : Cube m → ℕ} {B : Op (Cube m)} {i j : Cube m}

set_option exponentiation.threshold 2048

theorem fixed_mixed (ho : Function.Injective o) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) (hs : T ≤ 1/2^180) :
    let A := H o (cubeJ m) g u
    let ω := gibbs A T false
    MixedControl ω o (0.094*g) ∧
    (∀ f, dirichlet A ω (M f) ≤ 0.094*g^2*∑ i, f i^2) ∧
    (∀ i j, |crossed ω i j +
      g*leading (cubeJ m) cubeColor (fun y => zz ω y j) (g/20) i| ≤ g/2^76) := by
  refine ⟨fixed_control ho hg hl hu ht,fixed_slow ho hg hl hu ht,fun i j => ?_⟩
  simpa only [add_zero] using (cold_zero ho hg hl hu ht).point hs i j

end Chrono

end Reduction

end Kondo
