module

public import Kondo.KuboProject

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {A B X Y : Matrix I I ℝ}

variable {P : Matrix I I ℝ}

omit [DecidableEq I] in
theorem product (hs : P*P = P) (hx : P*X = X*P) (hy : P*Y = Y*P) :
    P*X*(P*Y) = P*(X*Y)*P := by
  have he : P*(X*Y) = X*Y*P := by
    rw [← Matrix.mul_assoc,hx,Matrix.mul_assoc,hy,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,unit hs hx,Matrix.mul_assoc,unit hs he]

omit [DecidableEq I] in
theorem double (hp : P*A = A*P) (hs : P*P = P) (hx : P*X = X*P) (T : ℝ) :
    comm (comm ((-1/T) • A) (P*X)) (P*X) = (1/T) • (P*comm X (comm A X)*P) := by
  have hc : P*comm A X = comm A X*P := by
    simp only [comm,mul_sub,sub_mul]
    rw [← Matrix.mul_assoc,hp,Matrix.mul_assoc,hx,← Matrix.mul_assoc P X,hx,
      Matrix.mul_assoc, hp,Matrix.mul_assoc _ X P,Matrix.mul_assoc _ A P]
  rw [comm_smul,comm_smul,comm_right A P X,comm_eq.mpr hp.symm,zero_mul,zero_add,
    comm,product hs hc hx,product hs hx hc,← sub_mul,← mul_sub,comm,neg_div,neg_smul,
    ← smul_neg,← neg_mul,← mul_neg,neg_sub]
  rfl

theorem selected (ha : Aᵀ = A) (ht : Pᵀ = P) (hp : P*A = A*P) (hs : P*P = P)
    (hx : P*X = X*P) (hy : Xᵀ = X) (T : ℝ) :
    let B := (-1/T) • A
    let i := integral B X (P*X*P)
    let z := trace (exp B * (P*(X*X)*P))
    0 ≤ i ∧ i ≤ z ∧ z-i ≤ trace (exp B * (P*comm X (comm A X)*P))/T/12 := by
  have h₁ : ((-1/T) • A)ᵀ = (-1/T) • A := by rw [transpose_smul,ha]
  have h₂ : (P*X)ᵀ = P*X := by rw [transpose_mul,ht,hy,hx]
  have h₃ := bounds h₁ h₂
  rw [product hs hx hx,double hp hs hx T,mul_smul_comm,trace_smul,smul_eq_mul,
    one_div,inv_mul_eq_div] at h₃
  dsimp only
  rw [twice (by rw [mul_smul_comm,hp,smul_mul_assoc]) hx]
  exact h₃

end Kubo

end Kondo
