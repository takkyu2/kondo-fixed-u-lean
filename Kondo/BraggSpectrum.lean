module

public import Kondo.BraggCut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

def shape (s : Finset (Cube m)) (k : Cube m) := ∑ i ∈ s, basis k i

theorem shape_pair (s : Finset (Cube m)) (i : Cube m) :
    ∑ k, shape s k * basis k i = if i ∈ s then (1:ℝ) else 0 := by
  simp only [shape,Finset.sum_mul]
  rw [sum_comm]
  simp only [basis_cols]
  simp

theorem shape_parseval (s : Finset (Cube m)) :
    ∑ k, (shape s k)^2 = (s.card:ℝ) := by
  simp only [sq]
  conv_lhs => arg 2; ext k; rhs; unfold shape
  simp only [Finset.mul_sum]
  rw [sum_comm]
  simp only [shape_pair]
  rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => ite_eq_left hi)]
  simp

theorem basis_cap (i k : Cube m) : |basis k i| ≤ 2/Real.sqrt (Fintype.card (Cube m):ℝ) := by
  have hh : |si k i| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans_eq (char_unit k i)
  rw [basis,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (by linarith only [co_abs k i,hh])) (Real.sqrt_nonneg _)

theorem shape_cap (s : Finset (Cube m)) (k : Cube m) :
    (shape s k)^2 ≤ 4*(s.card:ℝ)^2/(Fintype.card (Cube m):ℝ) := by
  have hx := (abs_sum_le_sum_abs (fun i => basis k i) s).trans
    (sum_le_sum (s:=s) (fun i _ => basis_cap i k))
  rw [sum_const,nsmul_eq_mul] at hx
  rw [shape,← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans_eq
  rw [mul_pow,div_pow,Real.sq_sqrt (volume m).le]
  ring

theorem dc (s : Finset (Cube m)) (i : Cube m) :
    shape s 0 * basis 0 i = (s.card:ℝ)/(Fintype.card (Cube m):ℝ) := by
  simp only [shape,Finset.sum_mul,split_basis,co,si,char_symm 0,char_zero,Complex.one_re,
    Complex.one_im,add_zero,sum_const,nsmul_eq_mul]
  ring

end Bragg

end Kondo
