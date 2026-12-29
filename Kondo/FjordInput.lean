module

public import Kondo.FjordShift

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

theorem fixed_response (m : ℕ) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) (ht' : T ≤ g^2/160) :
    Rep.Response m g u T := by
  have ht0 := range_T hg (hl.trans (by norm_num)) ht'
  exact ⟨hg,hl.trans (by norm_num),hu.1,by linarith only [hl,hu.2],ht,ht',
    fixed_slow (ordering_injective _) hg hl hu ht,fun {_} => fixed_shift hg hl hu ht ht0⟩

theorem fixed_grand (hs : CWalk.Size m (g/20)) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) (ht' : T ≤ g^2/160) :
    0.0004 * (Fintype.card (Cube m):ℝ) ≤ magnet (Rep.thermal m g u T) 0 :=
  (fixed_response m hg hl hu ht ht').grand hs (fixed_comparison
    (ordering_injective _) hg hl hu ht (range_T hg (hl.trans (by norm_num)) ht'))

end Chrono

end Reduction

end Kondo
