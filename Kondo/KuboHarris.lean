module

public import Kondo.KuboBalance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {A B X Y : Matrix I I ℝ}

theorem left (A X Y : Matrix I I ℝ) : pair A X Y 0 = trace (exp A * (Y*X)) := by
  rw [pair,bridge,zero_smul,exp_zero,one_mul,sub_zero,one_smul,
    Matrix.mul_assoc,trace_mul_comm X,Matrix.mul_assoc]

theorem right (A X Y : Matrix I I ℝ) : pair A X Y 1 = trace (exp A * (X*Y)) := by
  rw [pair,bridge,sub_self,zero_smul,exp_zero,mul_one,one_smul,Matrix.mul_assoc]

def integral (A X Y : Matrix I I ℝ) := ∫ s in (0:ℝ)..1, pair A X Y s

/-- The difference of the equal-time and Duhamel correlations. The
fourth derivative controls the sign of the corrected trapezoidal rule. -/
theorem bounds (ha : Aᵀ = A) (hx : Xᵀ = X) :
    0 ≤ integral A X X ∧ integral A X X ≤ trace (exp A * (X*X)) ∧
      trace (exp A * (X*X)) - integral A X X ≤ trace (exp A * comm (comm A X) X) / 12 := by
  have he : pair A X X 0 = pair A X X 1 := by rw [left,right]
  have hj (s : ℝ) : 0 ≤ pair A (comm A (comm A X)) X s := by
    simpa only [← second ha,hx] using pair_nonneg ha (comm A X) s
  have hk (s : ℝ) : 0 ≤ pair A (comm A (comm A (comm A (comm A X)))) X s := by
    simpa only [← fourth ha,hx] using pair_nonneg ha (comm A (comm A X)) s
  have hz (s : ℝ) : 0 ≤ pair A X X s := by simpa only [hx] using pair_nonneg ha X s
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) (fun s _ => hz s),?_,?_⟩
  · exact (upper (pair_deriv A X X) (pair_deriv _ _ _) (pair_cont _ _ _) hj he).trans_eq (right _ _ _)
  have hu := lower (pair_deriv A X X) (pair_deriv _ _ _) (pair_deriv _ _ _)
    (pair_deriv _ _ _) (pair_cont _ _ _) hk he
  rw [right,right,left,← trace_sub,← mul_sub] at hu
  exact sub_le_comm.mp hu

end Kubo

end Kondo
