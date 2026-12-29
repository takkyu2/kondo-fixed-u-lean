module

public import Kondo.EqualCost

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

set_option exponentiation.threshold 2048

theorem Cold.v_le (h : Cold o B g v u T) : |v| ≤ g := by
  rw [abs_of_nonneg h.knot.1];exact h.knot.2

theorem Cold.u_le (h : Cold o B g v u T) : |u| ≤ 1/2^253 := by
  rw [abs_of_nonneg h.fixed.1];exact h.fixed.2

theorem loc_unit {V : Type} [Fintype V] (i : V) : Cap (atSite i locZ) 1 :=
  (cap_z i).mono (by norm_num)

def Cold.run (h : Cold o B g v u T) (E : Levels (oneBody (cubeJ m))) (j : Cube m) :
    Lab (Cube m) where
  o := o
  J := cubeJ m
  B := B
  E := selectModes (to_free E)
  S := atSite j locZ
  T := T
  g := v
  u := u
  order := h.order
  hop := cube_symm
  spin := h.only
  symm := h.extra.sym
  probe := Only.loc j
  unit := loc_unit j
  temp := h.temp
  weak := h.v_le.trans (h.weak.trans (by norm_num))
  fixed := h.u_le.trans (by norm_num)

end Chrono

end Reduction

end Kondo
