module

public import Kondo.FjordCurve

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

theorem fixed_shift {a : ℝ} (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) (htg : T ≤ g/40)
    (ha : Cell T a) (i j : Cube m) :
    |Rep.field m g u T a i j -
      (shifted m (g/20) a * spin cubeColor (Rep.thermal m g u T)) i j| ≤ 0.00000592 := by
  obtain ⟨E⟩ := cube_levels m
  have ho := ordering_injective (Cube m)
  exact fixed_fit ho cube_symm (cube_bip m) cube_zero (fun k => (cube_abs k).le)
    hg hl hu.1 hu.2 ha.pos ha.small i j (fixed_control ho hg hl hu ht)
    (pure_words ho hg hl hu ht E j) (fixed_pointwise ho hg hl hu ht htg i j)

end Chrono

end Reduction

end Kondo
