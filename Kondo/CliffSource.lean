module

public import Kondo.CliffMoment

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

theorem Clear.source (h : Clear z g n) (d : Token (Slot V n)) :
    Cells (z.sourcePair [d]) (200*z.mass/2^253) := by
  have hp := z.mass_pos
  have hc : Cells (z.exchangePart [d]) (g*(9*z.mass)) :=
    fun i j => sum_dir i _ (by positivity)
      (fun e => h.double_pair (i.2.1,e) d (turn e i) j) h.coupling
  have hh : Cells (z.cubicPart [d]) (1/2^253*(125*z.mass)) := by
    intro i j
    rw [Lab.cubicPart,Matrix.of_apply,abs_mul,abs_neg,abs_mul,direction_abs,one_mul]
    exact mul_le_mul h.fixed (h.marked_four d _ _ _ _) (abs_nonneg _) (by positivity)
  rw [z.source_eq]
  exact (hc.add hh).mono (by linarith only [mul_le_mul_of_nonneg_right h.weak hp.le,hp])

end Chrono

end Reduction

end Kondo
