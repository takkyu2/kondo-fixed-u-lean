module

public import Kondo.FjordSlope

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

theorem Cold.slope (h : Cold o B g v u T) (ht : T ≤ g/40) :
    let ω := gibbs (H o (cubeJ m) v u + B) T false
    |ω (total (Cube m) exchange) - 2*v*ω (rkky (freeK (cubeJ m) (g/20)) cubeColor)| ≤
      3*((Fintype.card (Cube m):ℝ)*(4/10^18*g)) :=
  price_slope (by rw [transpose_add,H_trans _ _ _ _ cube_symm,h.extra.sym])
    (h.extra.plus _ _ _) h.temp (fun i => h.price ht i i)

end Chrono

end Reduction

end Kondo
