module

public import Kondo.EstuaryCold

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

theorem fixed_pointwise (ho : Function.Injective o) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) (hs : T ≤ g/40) (i j : Cube m) :
    let ω := gibbs (H o (cubeJ m) g u) T false
    |crossed ω i j + g*leading (cubeJ m) cubeColor (fun y => zz ω y j) (g/20) i| ≤
      4/10^18*g := by
  simpa only [add_zero] using (cold_zero ho hg hl hu ht).price hs i j

end Chrono

end Reduction

end Kondo
