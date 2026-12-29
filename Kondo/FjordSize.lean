module

public import Kondo.FjordInput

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

open Kondo.Cubic Kondo.Diffusion

theorem fixed_large (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) : Rep.BoxOrder g u := by
  have hd : 0 < g/20 := by positivity
  have hv : g/20 ≤ 1/10^15 := by linarith only [hl]
  unfold Rep.BoxOrder
  filter_upwards [CWalk.large hd hv] with m hm
  intro T ht ht'
  exact Window.normalized (fixed_grand hm hg hl hu ht ht')

end Chrono

end Reduction

end Kondo
