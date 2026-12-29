module

public import Kondo.EstuaryCut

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

theorem Cold.point (h : Cold o B g v u T) (ht : T ≤ 1/2^180) (i j : Cube m) :
    let ω := gibbs (H o (cubeJ m) v u + B) T false
    |crossed ω i j + v * leading (cubeJ m) cubeColor (fun y => zz ω y j) (g/20) i| ≤
      g/2^76 := by
  obtain ⟨E⟩ := cube_levels m
  exact (h.run E j).point (h.slow E j) (h.inverse E j) (cube_bip m) (h.clear E j)
    h.v_le (h.weak.trans (by norm_num)) ht j rfl i

theorem Cold.price (h : Cold o B g v u T) (ht : T ≤ g/40) (i j : Cube m) :
    let ω := gibbs (H o (cubeJ m) v u + B) T false
    |crossed ω i j + v * leading (cubeJ m) cubeColor (fun y => zz ω y j) (g/20) i| ≤
      4/10^18*g := by
  have hl : T ≤ 1/2^180 := ht.trans (by linarith only [h.weak])
  exact (h.point hl i j).trans (by linarith only [h.pos])

end Chrono

end Reduction

end Kondo
