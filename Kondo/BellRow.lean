module

public import Kondo.MeasurementCompare

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bell

open Choi Fold Sectors SpinSign

variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq S]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x a d : ℝ}

def arc (d x : ℝ) := d*x/(d+|x|)

theorem arc_bound (hd : 1 ≤ d) (x : ℝ) : |arc d x| ≤ d := by
  have h : 0 < d := by linarith
  rw [arc,abs_div,abs_of_pos (show 0 < d + |x| by positivity),abs_mul,abs_of_pos h,
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg d]

theorem arc_next (hd : 1 ≤ d) (ha : 1 ≤ a*d^2) (x : ℝ) :
    Real.exp (-(a*x^2)) ≤ 4 * (arc d (x+1) - arc d x) := by
  have h : 0 < d := by linarith
  have hp : 0 < a := pos_of_mul_pos_left (by linarith : 0 < a*d^2) (by positivity)
  have hn : x * |x+1| ≤ (x+1)*|x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ x+1 by linarith),mul_comm]
    rcases le_total (x+1) 0 with hy | hy
    · rw [abs_of_nonpos hx,abs_of_nonpos hy]
      exact le_of_eq (by ring)
    exact (mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg _)).trans
      (mul_nonneg hy (abs_nonneg _))
  have hz : (d+|x+1|)*(d+|x|) ≤ 4*d^2*(a*x^2+1) := by
    calc
      _ ≤ (2*(d+|x|))*(d+|x|) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [abs_add_le x 1,abs_nonneg x,abs_one (α := ℝ)]
      _ ≤ 4*(d^2+x^2) := by nlinarith [sq_nonneg (d-|x|),sq_abs x]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg x)]
  have h1 : 0 < d + |x+1| := by positivity
  have h2 : 0 < d + |x| := by positivity
  rw [Real.exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp (a*x^2))).trans ?_
  unfold arc
  rw [div_sub_div _ _ h1.ne' h2.ne',← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact hz.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hn h.le])
    (by positivity))

theorem row (hd : 1 ≤ d) (ha : 1 ≤ a*d^2) (n : ℕ) (y : ℝ) :
    ∑ i : Fin n, Real.exp (-(a*((i.val:ℝ)-y)^2)) ≤ 8*d := by
  let f (i : ℕ) := arc d (i-y)
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.exp (-(a*((i:ℝ)-y)^2)))]
  calc
    _ ≤ ∑ i ∈ range n, 4 * (f (i+1)-f i) := by
      refine sum_le_sum fun i _ => ?_
      unfold f
      rw [Nat.cast_add,Nat.cast_one,add_sub_right_comm]
      exact arc_next hd ha _
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_range_sub]
      unfold f
      linarith [(abs_le.mp (arc_bound hd ((n:ℝ)-y))).2,
        (abs_le.mp (arc_bound hd (((0:ℕ):ℝ)-y))).1]

end Bell

end Kondo
