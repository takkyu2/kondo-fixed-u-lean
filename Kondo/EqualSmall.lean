module

public import Kondo.EqualReal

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

theorem Cold.wired (h : Cold o B g v u T) (E : Levels (oneBody (cubeJ m))) (j : Cube m) :
    Aligned (h.run E j) E :=
  fun _ hn => (start_eq h.temp hn E).symm

theorem Cold.setup (h : Cold o B g v u T) (E : Levels (oneBody (cubeJ m))) (j : Cube m) :
    Setup (h.run E j) E (pin g) (1/2^29) :=
  pinned (h.wired E j) h.pos h.weak h.v_le h.u_le

theorem Lab.centered_loc {V : Type} [Fintype V] (z : Lab V) {j : V}
    (hs : z.S = atSite j locZ) (hp : Kondo.total V Kondo.plus * z.core = z.core * Kondo.total V Kondo.plus) :
    gibbs z.core z.T false z.S = 0 := by
  obtain ⟨L⟩ := Levels.exists_of_symm z.core_symm
  rw [hs,L.grand_eq z.temp]
  exact L.mean_z _ hp _

end Chrono

end Reduction

end Kondo
