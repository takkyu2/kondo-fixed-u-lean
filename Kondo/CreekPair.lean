module

public import Kondo.CliffMark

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

variable {V : Type} [Fintype V] {l : Pick V n} {z : Lab V}

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

set_option exponentiation.threshold 2048

theorem Clear.direct (h : Clear z g n) (d : Token (Slot V n)) (i j : Strand V n) :
    |z.value [d] [i,j]| ≤ 5*z.mass := by
  exact (h.mark_bound (l:=[d]) (by norm_num) i j).trans_eq (by norm_num)

theorem Clear.source0 (h : Clear z g n) :
    Cells (z.sourcePair (n:=n) []) (6*z.mass*g) := by
  have hp := z.mass_pos
  have hh : Cells (z.exchangePart (n:=n) []) (g*(5*z.mass)) :=
    fun i j => sum_dir i _ (by positivity)
      (fun e => h.direct (i.2.1,e) (turn e i) j) h.coupling
  rw [z.source_eq]
  exact (hh.add h.crude).mono (by linarith only [mul_pos hp h.pos])

end Chrono

end Reduction

end Kondo
