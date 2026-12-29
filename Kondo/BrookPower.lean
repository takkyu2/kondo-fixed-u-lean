module

public import Kondo.BrookScalar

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


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

theorem InverseRow.expense (he : InverseRow E) (ht : 0 < T) : Expense E T := by
  constructor
  · intro x
    exact (he.pass x (1/T) (continuous_const (y := (1:ℝ))) (flight_cont T)
      (by norm_num : (0:ℝ) ≤ 1/4) (fun _ h => flight_zero ht h)).trans_eq (by norm_num)
  intro x
  exact (he.pass x (1/T) (delay_cont T) (flight_cont T)
    zero_le_one (fun _ h => flight_one ht h)).trans (by norm_num)

end Chrono

end Reduction

end Kondo
