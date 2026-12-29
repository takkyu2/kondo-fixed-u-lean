module

public import Kondo.RetreatPrice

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

variable {I M L : Type} {F R D K U C H : I → I → ℝ}
  {B : L → L → ℝ} {T : I → L} {W : Weight I M} {X Y : List I}
  {m : List M} {P Q V : I → Poly I M} {A Z : Poly I M}
  {dt s t q δ g u a b : ℝ} {G : List M → List I → ℝ}

variable {p : ℝ} {k : Key I M}

theorem insert_eval (hz : InSector 0 Z) (hb : 0 ≤ b)
    (hp : budgetF Z (unitCost (q*s) (lowPrice s)) ≤ highPrice s ^ X.length)
    (hh : ∀ k : Key I M, sector 0 k →
      |insertions G id m [] k| ≤ b * unitCost (q*s) (lowPrice s) k) :
    |evalF Z (insertions G id m [])| ≤ b * highPrice s ^ X.length := by
  exact (evalF_abs (w := fun k => b * unitCost (q*s) (lowPrice s) k) Z
    (fun k hk => hh k (hz k hk))).trans ((budgetF_mul ..).le.trans
      (mul_le_mul_of_nonneg_left hp hb))

end Chrono

end Reduction

end Kondo
