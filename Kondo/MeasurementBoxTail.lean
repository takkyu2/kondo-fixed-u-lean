module

public import Kondo.MeasurementReflect

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

def cutoff (a : ℝ) (z : ℝ) := if a ≤ z then (1:ℝ) else 0

theorem cutoff_pos (a z : ℝ) : 0 ≤ cutoff a z := by unfold cutoff;split <;> norm_num

theorem cut_square {x y : ℝ} (h : |x| ≤ y/2) (a : ℝ) :
    x*x ≤ a^2 + y^2/4*cutoff a x + y^2/4*cutoff a (-x) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  unfold cutoff
  split_ifs with h1 h2 h3
  · nlinarith only [hh,sq_nonneg a,sq_nonneg y]
  · nlinarith only [hh,sq_nonneg a]
  · nlinarith only [hh,sq_nonneg a]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (not_le.mp h1).le) (sub_nonneg.mpr (not_le.mp h3).le)]

theorem cutoff_bound [dv : DecidableEq V] {ω : Op V →ₗ[ℝ] ℝ} (hw : State ω)
    (hp : ∀ i, η i * η i = 1) (a : ℝ) :
    let n := (Fintype.card V:ℝ)
    ω (M η*M η) ≤ (a*n)^2 + n^2/4 * ω (spin_test η (cutoff (a*n))) +
      n^2/4 * ω (spin_test η (fun x => cutoff (a*n) (-x))) := by
  have hi := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i = j))
  subst dv
  intro n
  rw [diag_M,diagonal_mul_diagonal,← diag_const hw ((a*n)^2),← smul_eq_mul (n^2/4),
    ← map_smul,← smul_eq_mul (n^2/4),← map_smul,← map_add,← map_add,
    spin_test,spin_test,← diagonal_smul,← diagonal_smul,diagonal_add,diagonal_add]
  apply diag_le hw
  intro x
  simpa only [Pi.smul_apply,smul_eq_mul] using cut_square (value_bound hp x) (a*n)

end Measurement

end Kondo
