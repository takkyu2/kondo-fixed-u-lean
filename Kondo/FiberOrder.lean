module

public import Kondo.FiberBlock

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

theorem joint_dot (x y : V → ℝ) (v w : L → ℝ) :
    Sum.elim x v ⬝ᵥ Sum.elim y w = x ⬝ᵥ y + v ⬝ᵥ w := by
  simp [dotProduct,Fintype.sum_sum_type]

def wide (h : Focus F R D A s)
    (t : Noise.Tri V F q 2) (f : Wick.Gram L D (9*amp s)) :
    Noise.Tri (V ⊕ L) (adjusted F A s) (orderWide q) 11 where
  left := leftWide t f R A
  right := rightWide t f
  pos := by norm_num
  rows := leftWide_size t f h
  cols := rightWide_size t f h.small
  eq i j hij := by
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [adjusted,joint_eq,tag,inverseTag,orderWide,leftWide,rightWide,
        Sum.elim_inl,Sum.elim_inr,joint_dot,dotProduct_zero,zero_dotProduct,
        zero_add,add_zero,inv_one,one_mul,mul_one] at hij ⊢
    · rw [bilinear_atoms,t.eq _ _ hij]
    · rw [dotProduct_smul,smul_eq_mul,focus_cross h f]
    · have he := single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,focus_both h f,mul_assoc]

end Chrono

end Reduction

end Kondo
