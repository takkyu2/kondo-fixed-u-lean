module

public import Kondo.GlowMatrix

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

theorem Cells.back (h : Cells (H-P*H) a) (he : Hᵀ = -H) :
    Cells (H-H*Pᵀ) a := by
  have ht := h.transpose
  rw [transpose_sub,transpose_mul,he,neg_mul,show -H - -(H*Pᵀ) = -(H-H*Pᵀ) by abel] at ht
  intro i j
  simpa only [Matrix.neg_apply,abs_neg] using ht i j

theorem Cells.corners (h : Cells (H-P*H) a) (he : Hᵀ = -H)
    (hp : schur P ≤ 1) (ha : 0 ≤ a) (hh : Cells (P*H*Pᵀ) b) :
    Cells H (a+(a+b)) := by
  have ht := ((h.back he).left hp ha).add hh
  rw [mul_sub,← mul_assoc,sub_add_cancel] at ht
  exact h.rebuild ht

end Chrono

end Reduction

end Kondo
