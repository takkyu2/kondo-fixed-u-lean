module

public import Kondo.RillCost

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

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


theorem Slow.small (h : Slow z g) (he : Expense z.E z.T) (hg : g ≤ 1/1000) (x y : V) :
    |z.induced x y| ≤ 0.18 := by
  have hu := abs_add_le (z.induced x y - z.stationary x y) (z.stationary x y)
  rw [sub_add_cancel] at hu
  linarith only [hu,h.replace he x y,h.stationary he x y,hg]

end Chrono

end Reduction

end Kondo
