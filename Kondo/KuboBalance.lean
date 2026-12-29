module

public import Kondo.KuboKernel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {A B X Y : Matrix I I ℝ}

theorem move (A X Y : Matrix I I ℝ) (s : ℝ) :
    pair A (comm A X) Y s = pair A X (comm Y A) s := by
  have h (t : ℝ) : A*exp (t • A) = exp (t • A)*A :=
    ((Commute.refl A).smul_right t).exp_right
  simp only [pair,bridge,comm,mul_sub,sub_mul,trace_sub]
  congr 1
  · rw [← Matrix.mul_assoc _ A,← h s]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A,h,Matrix.mul_assoc]

theorem second (ha : Aᵀ = A) (X : Matrix I I ℝ) (s : ℝ) :
    pair A (comm A (comm A X)) Xᵀ s = pair A (comm A X) (comm A X)ᵀ s := by
  rw [move,comm_trans,ha]

theorem fourth (ha : Aᵀ = A) (X : Matrix I I ℝ) (s : ℝ) :
    pair A (comm A (comm A (comm A (comm A X)))) Xᵀ s =
      pair A (comm A (comm A X)) (comm A (comm A X))ᵀ s := by
  rw [move,move,comm_trans,comm_trans,ha]

end Kubo

end Kondo
