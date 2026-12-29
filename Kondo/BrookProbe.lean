module

public import Kondo.BrookLab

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

theorem fixed_control (ho : Function.Injective o) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) :
    MixedControl (gibbs (H o (cubeJ m) g u) T false) o (0.094*g) := by
  obtain ⟨E⟩ := cube_levels m
  simpa only [add_zero] using (cold_zero ho hg hl hu ht).control E

end Chrono

end Reduction

end Kondo
