module

public import Kondo.SurgeParts

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

theorem clash_eq (X Y : Op V) : extent (comm X Y) = extent (comm Y X) := by
  have he (X Y : Op V) : extent (comm X Y) ≤ extent (comm Y X) := by
    rw [comm_swap]
    apply minimal
    simpa using (costed (comm Y X)).scale (-1)
  exact le_antisymm (he X Y) (he Y X)

variable {L : Levels A}

theorem Fast.cost_fwd (h : Fast L o 1 D a) (T : ℝ) :
    ∑ i, extent (comm (blur L 0 (leg o i)) D) ≤ margin T * a := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (margin_bounds T).2.1 h.1)
  refine (sum_le_sum fun i _ => ?_).trans (h.smooth_sum 0)
  rw [clash_eq,bracket,one_smul]
  exact le_rfl

theorem Fast.cost_bwd (h : Fast L o 1 D a) (T : ℝ) :
    ∑ i, extent (comm (second L T (leg o i)) D) ≤ margin T * a := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (margin_bounds T).2.2 h.1)
  rw [mul_assoc]
  refine (sum_le_sum fun i _ => ?_).trans (h.second_sum T)
  rw [clash_eq,bracket,one_smul]
  exact le_rfl

variable {E : Op V}

theorem left_bound (ho : Function.Injective o) (h : Profile L o D)
    (hw : State (gibbs A T false)) :
    |leftErr L T D E o| ≤ margin T * 32 * rms (gibbs A T false) (E*D) := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.fast.cost_bwd T) (rms_nn _ _)))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => (pairing hw _ _).trans (mul_le_mul_of_nonneg_right
    (rms_cap hw (Lieb.transpose ?_)) (rms_nn _ _))
  exact ((costed _).mul (Lieb.transpose (unit_leg ho i))).mono (mul_one _).le

theorem right_bound (h : Profile L o D) (hw : State (gibbs A T false))
    (ha : 0 ≤ a) (hh : ∀ i, rms (gibbs A T false) (Eᵀ * leg o i * D) ≤ a) :
    |rightErr L T D E o| ≤ margin T * 32 * a := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.fast.cost_fwd T) ha))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => (pairing hw _ _).trans ?_
  rw [transpose_mul,transpose_mul,transpose_transpose,h.symm,← Matrix.mul_assoc,
    mul_comm _ a]
  exact mul_le_mul (hh i) (rms_cap hw (costed _)) (rms_nn _ _) ha

end Surge

end Kondo
