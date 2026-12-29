module

public import Kondo.EqualTime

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

open Kondo.Gas

variable {m n r : ℕ} {dt s t q δ g u T b : ℝ} {E : Levels (oneBody (cubeJ m))}
  {U : List (Gas.Field (Cube m))} {y : Lab (Cube m)}

variable {o : Cube m → ℕ} {B : Op (Cube m)} {v : ℝ} {j i : Cube m}

theorem pinned_word (h : Setup y E (pin g) (1/2^29)) (hg : 0 < g)
    (hm : gibbs y.core y.T false y.S = 0) :
    Words y.o y.core y.S y.T g :=
  unit_word (V := Cube m) (z := y) hg (h.stocks hm)

structure Cold (o : Cube m → ℕ) (B : Op (Cube m)) (g v u T : ℝ) : Prop where
  order : Function.Injective o
  only : Only B
  extra : Extra o cubeColor B (0.001*g)
  pos : 0 < g
  weak : g ≤ 1/2^250
  knot : v ∈ Set.Icc 0 g
  fixed : u ∈ Set.Icc 0 (1/2^253)
  temp : 0 < T

end Chrono

end Reduction

end Kondo
