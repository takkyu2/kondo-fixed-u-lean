module

public import Kondo.CreekHigh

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

variable {V : Type} [Fintype V] {n : ℕ} {z : Lab V} {g : ℝ}
  {l : Pick V n} {W : List (Strand V n)}

set_option exponentiation.threshold 2048

theorem Clear.double_pair (h : Clear z g n) (d e : Token (Slot V n)) (i j : Strand V n) :
    |z.value [d,e] [i,j]| ≤ 9*z.mass :=
  (h.mark_bound (l:=[d,e]) (by norm_num) i j).trans_eq (by norm_num)

theorem Clear.charge_four (h : Clear z g n) (d : Token (Slot V n)) (hw : W.length = 3)
    (i : Strand V n) :
    |z.force [d] W i| ≤ z.mass/2^187 := by
  have hp := z.mass_pos
  have hx (e : Dir) : |z.value [(i.2.1,e),d] (turn e i :: W)| ≤ 2^39*z.mass :=
    (h.safe.1 _ _ (by norm_num [hw])).trans_eq (by simp [hw];ring)
  have hy : |z.value [d] (cubicWord i.1 i.2.1 i.2.2 ++ W)| ≤ 2^56*z.mass :=
    (h.safe.1 _ _ (by norm_num [hw,cubicWord])).trans_eq (by simp [hw,cubicWord];ring)
  rw [z.force_eq]
  refine (abs_add_le _ _).trans ((add_le_add (sum_dir i _ (by positivity) hx h.coupling)
    (pair_bill (b := z.value [d] (cubicWord i.1 i.2.1 i.2.2 ++ W))
      (show |-(direction i.1 * z.u)| ≤ 1/2^253 by simpa only [abs_neg,abs_mul,
        direction_abs,one_mul] using h.fixed) hy)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h.weak hp.le,hp]

end Chrono

end Reduction

end Kondo
