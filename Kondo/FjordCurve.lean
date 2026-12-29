module

public import Kondo.FjordSpin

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

theorem fixed_comparison (ho : Function.Injective o) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) (htg : T ≤ g/40) :
    Rep.Comparison o (cubeJ m) cubeColor g u T (Real.log (20/g)) := by
  have hw := DOS.cube_weak m (DOS.small hg (hl.trans (by norm_num)))
  refine ⟨hw,ho,cube_symm,cube_bip m,hu.1,ht,?_⟩
  intro R hr v hv
  have he := Interpolate.auxiliary hw o cube_symm (cube_bip m) hv hr
  let K := freeK (cubeJ m) (g/20)
  let B := g^2 • rkky R cubeColor + (0-v^2) • rkky K cubeColor
  have hb : Only B := ((Only.energy R cubeColor).scale _).add
    ((Only.energy K cubeColor).scale _)
  have h : Cold o B g v u T := ⟨ho,hb,he,hg,hl,hv,hu,ht⟩
  dsimp only
  rw [Rep.curve_eq]
  exact h.slope htg

end Chrono

end Reduction

end Kondo
