module

public import Kondo.MomentCostBasic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace MomentCost

open Gas Readout Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Z : Op V} {g v u T h s : ℝ} {m : ℕ}

theorem pair (i : V) (t : ℝ) :
    exp (t • atSite i locZ) + exp ((-t) • atSite i locZ) =
      (2*Real.cosh (t/2)) • (1 : Op V) := by
  rw [diag_z,← diagonal_smul,← diagonal_smul,Matrix.exp_diagonal,Matrix.exp_diagonal]
  ext x y
  by_cases he : x = y
  · subst y
    simp only [Matrix.add_apply,Matrix.diagonal_apply_eq,Pi.coe_exp,Pi.smul_apply,smul_eq_mul,
      ← Real.exp_eq_exp_ℝ,Real.cosh_eq,Matrix.smul_apply,one_apply_eq,spinVal]
    cases Fold.spin (x i) <;> norm_num [Fold.zval,Fold.num] <;> ring_nf
  · simp [he]

theorem factor (i : V) (t : ℝ) (hw : Commute (atSite i px) A) :
    trace (A * exp (t • atSite i locZ)) = trace A * Real.cosh (t/2) := by
  let P := atSite i px
  have hs : SemiconjBy P (t • atSite i locZ) ((-t) • atSite i locZ) := by
    unfold SemiconjBy P
    rw [mul_smul_comm,local_flip,smul_neg,neg_smul,neg_mul,smul_mul_assoc]
  have hse : P * exp (t • atSite i locZ) = exp ((-t) • atSite i locZ) * P := hs.exp_right.eq
  have ht : trace (A * exp (t • atSite i locZ)) = trace (A * exp ((-t) • atSite i locZ)) := by
    calc
      _ = trace (P * (P * (A * exp (t • atSite i locZ)))) := by
        rw [← mul_assoc,square,one_mul]
      _ = _ := by
        rw [trace_mul_comm P,← mul_assoc P,hw.eq,mul_assoc A P,hse,
          mul_assoc,mul_assoc,square,mul_one]
  have h := congrArg (fun B => trace (A*B)) (pair i t)
  simp only [mul_add,trace_add,← ht,mul_smul_comm,mul_one,trace_smul,smul_eq_mul] at h
  linarith

end MomentCost

end Kondo
