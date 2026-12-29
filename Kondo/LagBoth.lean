module

public import Kondo.LagReverse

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

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

theorem Slow.bound {z : Lab V} (h : Slow z g) (hs : 0 ≤ t) (hl : t ≤ 1/z.T) (i : V) :
    |z.markedTime i t - z.staticPair i| ≤ 4*g*delay z.T t :=
  (lag_cost z.core_symm z.temp hs hl (z_symmetric i) h.symmetric
    (mul_pos (by norm_num) h.pos) (h.speed i) z.unit).trans_eq (by ring)

theorem Slow.static_bound {z : Lab V} (h : Slow z g) (i : V) : |z.staticPair i| ≤ 1/4 := by
  have ht := FilterSpin.grand_state z.core_symm z.temp
  exact (((cap_z i).mul h.half).mean ht).trans_eq (by norm_num)

theorem Cold.slow {f : Cube m → ℕ} {Y : Op (Cube m)} {v : ℝ} (h : Cold f Y g v u T)
    (E : Levels (oneBody (cubeJ m))) (j : Cube m) :
    Slow (h.run E j) g :=
  ⟨h.pos,cap_z j,z_symmetric j,fun i => torque_cap h.v_le (h.extra.bound i)⟩

end Chrono

end Reduction

end Kondo
