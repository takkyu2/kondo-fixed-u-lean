module

public import Kondo.PrismDual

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

def Cells (A : Matrix I I ℝ) (a : ℝ) := ∀ i j, |A i j| ≤ a

theorem Cells.left (h : Cells A a) (hb : schur B ≤ 1) (ha : 0 ≤ a) :
    Cells (B*A) a := by
  intro i j
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k, |B i k| * a := sum_le_sum fun k _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h k j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right ((Mesh.schur_row _ _).trans hb) ha).trans_eq (one_mul a)

omit [Fintype I] in
theorem Cells.transpose (h : Cells A a) : Cells Aᵀ a := fun i j => h j i

theorem Cells.right (h : Cells A a) (hb : schur B ≤ 1) (ha : 0 ≤ a) :
    Cells (A*Bᵀ) a := by
  have hh := (h.transpose.left hb ha).transpose
  rw [transpose_mul,transpose_transpose] at hh
  exact hh

theorem Cells.both (h : Cells (A*F*Aᵀ) a) (hr : schur R ≤ 1) (ha : 0 ≤ a) :
    Cells (R*A*F*(R*A)ᵀ) a := by
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using (h.left hr ha).right hr ha

end Chrono

end Reduction

end Kondo
