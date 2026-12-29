module

public import Kondo.GoldenBound
public import Kondo.SquareLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Info Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}

def exclude (V : Type) [Fintype V] (c : Bool) : Op V := 1 - selectQ V c
def penalize (A : Op V) (T : ℝ) (c : Bool) (t : ℝ) :=
  A + (T*t) • exclude V c

theorem exclude_diag (c : Bool) (v : Config V → ℝ) :
    Commute (diagonal v) (exclude V c) := by
  unfold exclude
  apply Commute.sub_right (Commute.one_right _)
  exact select_comm (A := diagonal v)
    (by rw [charge_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal]
        congr 1
        exact funext fun _ => mul_comm _ _) c |>.symm

theorem selector (V : Type) [Fintype V] (c : Bool) (t : ℝ) :
    exp ((-t) • exclude V c) = selectQ V c + Real.exp (-t) • exclude V c := by
  cases c
  · simp [exclude,selectQ]
  simp only [exclude,selectQ,↓reduceIte,chargeZero]
  rw [← diagonal_one,diagonal_sub,← diagonal_smul,Matrix.exp_diagonal,← diagonal_smul,diagonal_add]
  congr 1
  funext i
  rw [Pi.coe_exp,← Real.exp_eq_exp_ℝ]
  simp only [Pi.smul_apply,smul_eq_mul]
  split <;> simp

theorem penalize_symm (ha : Aᵀ = A) (T : ℝ) (c : Bool) (t : ℝ) :
    (penalize A T c t)ᵀ = penalize A T c t := by
  simp only [penalize,transpose_add,ha,transpose_smul,exclude,transpose_sub,select_t,transpose_one]

theorem factor (hc : Commute A (selectQ V c)) (ht : 0 < T) (t : ℝ) :
    heat (penalize A T c t) T = heat A T * (selectQ V c + Real.exp (-t) • exclude V c) := by
  have hx : Commute A (exclude V c) := (Commute.one_right A).sub_right hc
  rw [heat,penalize,smul_add,smul_smul,show (-1/T)*(T*t) = -t by field_simp,
    Matrix.exp_add_of_commute _ _ ((hx.smul_left _).smul_right _),selector,heat]

end Measurement

end Kondo
