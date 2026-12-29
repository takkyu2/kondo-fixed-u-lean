module

public import Kondo.CliffFree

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {T e a b t : ℝ} {n : ℕ} {E : Levels (oneBody J)}

theorem Lab.free_unit (z : Lab V) (hn : 0 < n) (i j : Gas.Field (Slot V n)) :
    |z.F n i j| ≤ 1 := by
  rw [Lab.F,grid_eq,Pi.sub_apply,Pi.sub_apply,Gas.kernel_sub]
  exact kernel_size (centered_size z.E z.temp hn) i j

end Chrono

end Reduction

end Kondo
