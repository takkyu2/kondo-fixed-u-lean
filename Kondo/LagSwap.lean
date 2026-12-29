module

public import Kondo.LagMass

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

theorem double_bound (T : ℝ) (ha : 0 < a) (hx : Cap X a) (hy : Cap Y 1) :
    (∑ i, ∑ j, ((L.eqm T).p i + (L.eqm T).p j) *
      (|L.rep X i j| * |L.rep Y j i|)) ≤ 2*a := by
  have hu := column_bound L T ha hx.tr hy.tr
  rw [columnPrice,sum_comm] at hu
  simp only [L.rep_trans,Matrix.transpose_apply] at hu
  rw [two_mul]
  simp only [add_mul,sum_add_distrib]
  exact add_le_add hu (column_bound L T ha hx hy)

theorem balance (ht : 0 < T) (i j : Kondo.Config V) :
    (L.eqm T).p i * Real.exp ((1/T)*(L.e i - L.e j)) = (L.eqm T).p j := by
  simp only [Levels.eqm,Levels.raw,ite_eq_right ht.ne',div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  ring

end Chrono

end Reduction

end Kondo
