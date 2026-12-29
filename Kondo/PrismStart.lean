module

public import Kondo.PrismSplit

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

theorem gate_begin [DecidableEq I] [Nonempty I] (hs : 0 < s)
    (h : Division F D C (1 : Matrix I I ℝ)) (hc : schur (dt • C) ≤ 676/s) : Gate dt s F 1 D := by
  refine ⟨schur_one.le,?_⟩
  rw [sandwich h,add_sub_cancel_right]
  exact hc.trans (by gcongr;norm_num)

theorem stamp_schur [DecidableEq I] (hd : 0 < dt) (h : schur A ≤ a) :
    schur (dt • Matrix.of (Reduction.packet dt A)) ≤ a := by
  change schur (stamp dt A) ≤ a
  exact schur_bound (stamp_le hd h) (by rw [stamp_flip,norm_neg];exact stamp_le hd h)

end Chrono

end Reduction

end Kondo
