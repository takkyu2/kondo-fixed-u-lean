module

public import Kondo.PinchMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pinch

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P : Op V} {g u T a b t : ℝ} {ω : Probe V}

def fraction (A : Op V) (T : ℝ) :=
  partitionQ A T true / partitionQ A T false

theorem project (hc : Commute (selectQ V true) A) (hp : 0 < partitionQ A T true) (Y : Op V) :
    gibbs A T false (Y * selectQ V true) = fraction A T * gibbs A T true Y := by
  have hh : Commute (selectQ V true) (heat A T) := (hc.smul_right (-1/T)).exp_right
  have he : trace (heat A T * (selectQ V true * Y * selectQ V true)) =
      trace (heat A T * (Y * selectQ V true)) := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,hh.eq,
      Matrix.mul_assoc,← Matrix.mul_assoc (selectQ V true),select_sq,
      ← Matrix.mul_assoc,← hh.eq,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]
  change trace (_ * (selectQ V false * (Y * selectQ V true) * selectQ V false)) / _ =
    _ * (trace (heat A T * (selectQ V true * Y * selectQ V true)) / _)
  rw [he,show selectQ V false = 1 by simp [selectQ],one_mul,mul_one,fraction]
  field_simp

variable (L : Levels (H o J g u))

theorem jump (h : Grid o J g u) (hp : 0 < partitionQ (H o J g u) T true)
    (hq : 0 < partitionQ (H o J g u) T false) :
    fraction (H o J g u) T * (Fintype.card V/2:ℝ) ≤
      gibbs (H o J g u) T false (witness L o T * gate V) := by
  have hc : Commute (selectQ V true) (H o J g u) := select_comm (charge_H _ _ _ _) _
  refine (mul_le_mul_of_nonneg_left (retained L h hp) (div_pos hp hq).le).trans_eq ?_
  rw [tested,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [blurred_cut,← Matrix.mul_assoc,project hc hp]
  rfl

include L in
theorem square (h : Grid o J g u) (hp : 0 < partitionQ (H o J g u) T true)
    (hq : 0 < partitionQ (H o J g u) T false) :
    (fraction (H o J g u) T * (Fintype.card V/2:ℝ))^2 ≤
      Lieb.cost * (32 * margin T^2 * Fintype.card V) := by
  have hw := Fluct.active (H_trans _ _ _ _ h.symm) hq
  have hh := hw.cs (witness L o T)ᵀ (gate V)
  rw [transpose_transpose] at hh
  refine (pow_le_pow_left₀ (mul_nonneg (div_pos hp hq).le (by positivity)) (jump L h hp hq) 2).trans
    (hh.trans ?_)
  have hn := hw.2.2 (witness L o T)ᵀ
  rw [transpose_transpose] at hn
  have hc := (closed V).state hw
  rw [one_pow] at hc
  exact (mul_le_of_le_one_right hn hc).trans (fluctuation L h hw)

end Pinch

end Kondo
