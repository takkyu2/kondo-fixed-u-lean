module

public import Kondo.LadderAction

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable [Fintype I]

theorem lr (A : Matrix I I ℝ) (W : I → Wire I M) (B : Matrix I I ℝ) :
    onLeft A (onRight W B) = onRight (onLeft A W) B := by
  apply section_ext
  intro m
  rw [section_left,section_right,section_right,section_left,mul_assoc]

theorem ll (A B : Matrix I I ℝ) (W : I → Wire I M) :
    onLeft A (onLeft B W) = onLeft (A*B) W := by
  apply section_ext
  intro m
  rw [section_left,section_left,section_left,mul_assoc]

theorem rr (W : I → Wire I M) (A B : Matrix I I ℝ) :
    onRight (onRight W A) B = onRight W (A*B) := by
  apply section_ext
  intro m
  rw [section_right,section_right,section_right,mul_assoc]

theorem left_plus (A : Matrix I I ℝ) (W Z : I → Wire I M) :
    onLeft A (W+Z) = onLeft A W + onLeft A Z := by
  apply section_ext
  intro m
  rw [section_left,section_add,section_add,section_left,section_left,mul_add]

theorem right_plus (W Z : I → Wire I M) (A : Matrix I I ℝ) :
    onRight (W+Z) A = onRight W A + onRight Z A := by
  apply section_ext
  intro m
  rw [section_right,section_add,section_add,section_right,section_right,add_mul]

def both (A : Matrix I I ℝ) (W : I → Wire I M) := onLeft A (onRight W A)

theorem section_both (W : I → Wire I M) (A : Matrix I I ℝ) (m : List M) :
    sectionAt (both A W) m = A * sectionAt W m * A := by
  rw [both,section_left,section_right,mul_assoc]

theorem both_plus (A : Matrix I I ℝ) (W Z : I → Wire I M) :
    both A (W+Z) = both A W + both A Z := by rw [both,right_plus,left_plus];rfl

theorem both_comm (he : A*B = B*A) (W : I → Wire I M) :
    both A (both B W) = both B (both A W) := by
  apply section_ext
  intro m
  simp only [section_both]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,he]
  simp only [mul_assoc]
  rw [he]

end Reduction

end Kondo
