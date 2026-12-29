module

public import Kondo.OmitWord

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {T e a b t : ℝ} {n : ℕ} {E : Levels (oneBody J)}

theorem fermi_growth (ht : 0 < T) (ha : 0 ≤ t) (hb : t ≤ 1/T) (e : ℝ) :
    |Real.exp (t*e) * fermi T e| ≤ 1 := by
  rw [fermi,ite_eq_right ht.ne',← div_eq_mul_inv,abs_of_pos (by positivity),
    div_le_iff₀ (by positivity),one_mul]
  rcases le_total 0 e with he|he
  · have hx : t*e ≤ e/T := (mul_le_mul_of_nonneg_right hb he).trans_eq (by ring)
    exact (Real.exp_le_exp.mpr hx).trans (le_add_of_nonneg_left zero_le_one)
  exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha he)).trans
    (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem thermal_mode (ht : 0 < T) (ha : a ∈ Set.Icc 0 (1/T)) (hb : b ∈ Set.Icc 0 (1/T))
    (e : ℝ) : |Real.exp ((b-a)*e) *
      (if b < a then fermi T (-e) else -fermi T e)| ≤ 1 := by
  split
  next h =>
    rw [show (b-a)*e = (a-b)*(-e) by ring]
    exact fermi_growth ht (sub_nonneg.mpr h.le) ((sub_le_self _ hb.1).trans ha.2) _
  next h =>
    rw [mul_neg,abs_neg]
    exact fermi_growth ht (sub_nonneg.mpr (le_of_not_gt h)) ((sub_le_self _ ha.1).trans hb.2) _

omit [Fintype V] in
theorem tick_span (ht : 0 < T) (hn : 0 < n) (x : Slot V n) :
    clock (rowStep T n) x ∈ Set.Icc 0 (1/T) := by
  have hd := step_pos ht hn
  unfold clock
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right (show (x.1.val:ℝ) ≤ n by exact_mod_cast x.1.isLt.le)
    hd.le).trans_eq (step_exact T hn)

end Chrono

end Reduction

end Kondo
