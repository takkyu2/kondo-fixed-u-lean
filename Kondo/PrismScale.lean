module

public import Kondo.PrismSquare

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

variable {V : Type} [Fintype V] {l : Pick V n} (z : Lab V)

abbrev Pane (V : Type) (n : ℕ) := Matrix (Strand V n) (Strand V n) ℝ

def Lab.group (R D : Pane V n) := unfoldWeight (z.seed n) (z.F n) R D id

theorem Lab.group_nil {R D A : Pane V n} (h : Focus (z.F n) R D A s) :
    z.group R D [] [] = z.value (n := n) [] [] := by
  rw [group,z.smooth_exact h.cross h.gap_add,Noise.mix_nil]
  rfl

theorem Lab.group_pair {R D A : Pane V n} (h : Focus (z.F n) R D A s)
    (i j : Strand V n) :
    z.group R D [] [i,j] =
      (A*z.pairs (n := n) []*Aᵀ) i j + gap (z.F n) D A i j * z.group R D [] [] := by
  rw [z.group_nil h,group,z.smooth_exact h.cross h.gap_add,mixed_two]
  change spread (z.value (n:=n) []) [A i,A j] + gap (z.F n) D A i j *
    z.value (n:=n) [] [] = _
  rw [spread_two]
  rfl

end Chrono

end Reduction

end Kondo
