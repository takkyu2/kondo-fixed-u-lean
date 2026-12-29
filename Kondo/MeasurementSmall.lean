module

public import Kondo.MeasurementTail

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
variable {a b d : ℝ} {θ : ℕ → ℝ}

theorem small (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hs : 0 ≤ s)
    (a : ℝ) (c : Bool) (m : ℕ) :
    let n := (Fintype.card (Cube m):ℝ)
    moment g u T s c m ≤ Real.exp (2*s*a*n) + Real.exp (s*n) * tail g u T a c m := by
  intro n
  have hw := active hg hu ht c m
  unfold tail event moment measured
  rw [← diag_const hw (Real.exp _),← smul_eq_mul (Real.exp (s*n)),← map_smul,← diagonal_smul,← map_add,
    diagonal_add]
  apply diag_le hw
  intro x
  rw [Pi.smul_apply,smul_eq_mul]
  split
  · rw [mul_one]
    refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hx := (abs_le.mp (value_bound (cube_bip m).1 x)).2
    dsimp [n]
    linarith only [mul_le_mul_of_nonneg_left hx hs]
  rename_i h
  rw [mul_zero,add_zero,Real.exp_le_exp,mul_assoc (2*s)]
  exact mul_le_mul_of_nonneg_left (not_le.mp h).le (by positivity)

theorem improbable (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hs : 0 < s)
    (h1 : s ≤ 1) (c : Bool) (m : ℕ) (a : ℝ)
    (hb : (gap g u T s c m + g*s^2)/(2*T*s) ≤ b) :
    tail g u T a c m ≤ Real.exp (-(2*s*(a-b))*(Fintype.card (Cube m):ℝ)) := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (2*s*a*(Fintype.card (Cube m):ℝ)))
  refine (large hg hu ht hs.le a c m).trans ((bounds hg hu ht hs.le h1 c m).2.trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp,div_le_iff₀ ht]
  rw [div_le_iff₀ (by positivity)] at hb
  linarith only [mul_le_mul_of_nonneg_right hb (Cubic.volume m).le]

end Measurement

end Kondo
