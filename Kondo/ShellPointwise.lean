module

public import Kondo.ShellSplit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D H C A B Z : Matrix I I ℝ}
  {s t dt β a b : ℝ}

theorem schur_of_entry (h : ∀ i j, |A i j| ≤ |B i j|) : schur A ≤ schur B := by
  apply schur_bound <;> apply from_rows (schur_pos _) <;> intro i
  · exact (sum_le_sum fun j _ => h i j).trans (schur_row B i)
  exact (sum_le_sum fun j _ => h j i).trans (schur_col B i)

theorem deriv_entry (f : I → ℝ) (A : Matrix I I ℝ) (i j : I) :
    |comm (diagonal f) A i j| = |f i - f j| * |A i j| := by
  rw [comm,Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm (A i j),← sub_mul,abs_mul]

theorem deriv_edge (f : I → ℝ) (r : ℝ) (hr : 0 < r)
    (h : ∀ i j, A i j ≠ 0 → |f i-f j| ≤ r) :
    schur (comm (diagonal f) A) ≤ r * schur A := by
  rw [← abs_of_pos hr,← schur_scale]
  apply schur_of_entry
  intro i j
  rw [deriv_entry,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr]
  by_cases he : A i j = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_right (h i j he) (abs_nonneg _)

theorem deriv_dist (d : I → I → ℝ) (h : ∀ i, d i i = 0)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    (hc : ∀ i, schur (comm (diagonal (d i)) A) ≤ a) (ha : 0 ≤ a) :
    schur (Matrix.of (fun i j => d i j*A i j)) ≤ a := by
  apply schur_bound <;> apply from_rows ha <;> intro i
  · have he := (schur_row _ i).trans (hc i)
    simpa only [of_apply,deriv_entry,h,zero_sub,abs_neg,abs_mul,
      abs_of_nonneg (hn _ _)] using he
  have he := (schur_col _ i).trans (hc i)
  simpa only [of_apply,transpose_apply,deriv_entry,h,sub_zero,abs_mul,
    fun j => hs j i,abs_of_nonneg (hn _ _)] using he

end Mesh

end Kondo
