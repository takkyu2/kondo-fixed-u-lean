module

public import Kondo.FiberRow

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

variable {I L V : Type} [Fintype I] [Fintype L] [Fintype V]
  {F R D A : I → I → ℝ} {s b a : ℝ} {q : I → ℕ}

def gap (F D A : I → I → ℝ) (i j : I) := D i j - bilinear F (A i) (A j)

theorem size_minus (x y : I → ℝ) : size (x-y) ≤ size x + size y := by
  rw [sub_eq_add_neg]
  simpa [size] using size_add x (-y)

def gapGram (hf : ∀ i j, F j i = -F i j) (h : Focus F R D A s)
    (f : Wick.Gram L D (9*amp s)) : Wick.Gram L (gap F D A) (18*amp s) where
  left i := f.left i - weave A (weave R f.left) i
  right := f.right
  pos := mul_nonneg (by norm_num) (amp_pos h.small).le
  skew i j := by rw [gap,gap,f.skew i j,bilinear_skew hf]; ring
  eq i j := by rw [dotProduct_sub,f.eq,dotProduct_comm (f.right j),focus_both h f];rfl
  left_le i := (size_minus _ _).trans ((add_le_add (f.left_le i)
    (weave_size h.mask (weave_size h.path f.left_le) i)).trans_eq (by ring))
  right_le i := (f.right_le i).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (amp_pos h.small).le)

end Chrono

end Reduction

end Kondo
