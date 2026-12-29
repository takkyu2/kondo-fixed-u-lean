module

public import Kondo.CliffSource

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

variable {W : List (Strand V n)}

theorem Clear.six (h : Clear z g n) (hw : W.length = 3) (i : Strand V n) :
    |z.value [] (cubicWord i.1 i.2.1 i.2.2 ++ W)| ≤ 2^105*z.mass*g := by
  refine (h.safe.2 (cubicWord i.1 i.2.1 i.2.2 ++ W) (by norm_num [cubicWord,hw])).trans_eq ?_
  rw [mul_comm 2 z.mass,mul_assoc z.mass 2,pin_ratio h.pos zero_lt_one]
  simp only [cubicWord,List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd,hw,div_one]
  ring

theorem Clear.force (h : Clear z g n) (hw : W.length = 3) (i : Strand V n) :
    |z.force [] W i| ≤ 126*z.mass*g := by
  have hp := z.mass_pos
  have hh (d : Dir) : |z.value [(i.2.1,d)] (turn d i :: W)| ≤ 125*z.mass :=
    h.marked_three _ hw _
  rw [z.force_eq]
  refine (abs_add_le _ _).trans ((add_le_add (sum_dir i _ (by positivity) hh h.coupling)
    (pair_bill (b := z.value [] (cubicWord i.1 i.2.1 i.2.2 ++ W))
      (show |-(direction i.1 * z.u)| ≤ 1/2^253 by simpa only [abs_neg,abs_mul,
        direction_abs,one_mul] using h.fixed) (h.six hw i))).trans ?_)
  linarith only [mul_pos hp h.pos]

end Chrono

end Reduction

end Kondo
