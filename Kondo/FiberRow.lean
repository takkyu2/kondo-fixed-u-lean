module

public import Kondo.HazeBind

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

def weave (A : I → I → ℝ) (x : I → L → ℝ) (i : I) (k : L) :=
  ∑ j, A i j * x j k

theorem weave_size (ha : schur (Matrix.of A) ≤ 1) {x : I → L → ℝ}
    (hx : ∀ i, size (x i) ≤ b) (i : I) :
    size (weave A x i) ≤ b := convex_bound ha x hx i

theorem weave_dot (A : I → I → ℝ) (x : I → L → ℝ) (i : I) (y : L → ℝ) :
    weave A x i ⬝ᵥ y = ∑ j, A i j * (x j ⬝ᵥ y) := by
  simp only [weave,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

theorem focus_cross (h : Focus F R D A s) (f : Wick.Gram L D (9*amp s)) (i j : I) :
    weave R f.left i ⬝ᵥ f.right j = bilinear F (atom i) (A j) := by
  rw [bilinear_left,h.cross,weave_dot]
  exact sum_congr rfl fun v _ => by rw [dotProduct_comm,f.eq]

theorem focus_both (h : Focus F R D A s) (f : Wick.Gram L D (9*amp s)) (i j : I) :
    weave A (weave R f.left) i ⬝ᵥ f.right j = bilinear F (A i) (A j) := by
  rw [weave_dot,bilinear]
  exact sum_congr rfl fun v _ => by rw [focus_cross h f,bilinear_left]

end Chrono

end Reduction

end Kondo
