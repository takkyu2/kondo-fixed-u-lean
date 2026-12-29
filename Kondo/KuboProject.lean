module

public import Kondo.KuboTrace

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
theorem unit (hs : P*P = P) (hx : P*X = X*P) : P*X*P = P*X := by
  rw [Matrix.mul_assoc,← hx,← Matrix.mul_assoc,hs]

theorem once (hp : P*A = A*P) (hs : P*P = P) (hx : P*X = X*P) :
    integral A X P = trace (exp A * (P*X*P)) := by
  have he (s : ℝ) : pair A X P s = trace (exp A * (P*X*P)) := by
    have h : P*exp (s • A) = exp (s • A)*P :=
      ((show Commute P A from hp).smul_right s).exp_right
    rw [pair,bridge,Matrix.mul_assoc,trace_mul_comm (exp (s • A)*X),Matrix.mul_assoc,
      ← Matrix.mul_assoc P,h,Matrix.mul_assoc,← Matrix.mul_assoc (exp _),
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
      ← add_smul,sub_add_cancel,one_smul,unit hs hx]
  simp only [integral,he,intervalIntegral.integral_const,sub_zero,one_smul]

theorem twice (hp : P*A = A*P) (hx : P*X = X*P) :
    integral A X (P*X*P) = integral A (P*X) (P*X) := by
  have he (s : ℝ) : pair A X (P*X*P) s = pair A (P*X) (P*X) s := by
    have h : exp ((1-s) • A)*P = P*exp ((1-s) • A) :=
      ((show Commute P A from hp).smul_right (1-s)).exp_right.symm
    simp only [pair,bridge,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (exp ((1-s) • A)),h,← Matrix.mul_assoc X,← hx,
      ← Matrix.mul_assoc X P,← hx]
    simp only [Matrix.mul_assoc]
  simp only [integral,he]

end Kubo

end Kondo
