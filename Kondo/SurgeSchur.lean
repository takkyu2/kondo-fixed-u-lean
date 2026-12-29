module

public import Kondo.SurgeCompare
public import Kondo.KuboWindow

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

theorem one_pair (x y z : ℝ) : 2*(x*y*z) ≤ |z| * x^2 + |z| * y^2 := by
  have h := mul_le_mul_of_nonneg_right
    (show 2*(|x| * |y|) ≤ x^2+y^2 by nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y])
    (abs_nonneg z)
  have h' := le_abs_self (x*y*z)
  rw [abs_mul,abs_mul] at h'
  linarith

theorem row_estimate [dv : DecidableEq V] (hw : State ω) (hb : ∀ i, ∑ j, |zz ω i j| ≤ a)
    (f : V → ℝ) : ω (M f*M f) ≤ a * ∑ i, f i^2 := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have hh : ∑ j, ∑ i, |zz ω i j| * f i^2 ≤ a * ∑ i, f i^2 := by
    rw [sum_comm,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
  have ht : ∑ j, ∑ i, |zz ω i j| * f j^2 ≤ a * ∑ i, f i^2 := by
    rw [sum_comm]
    have he : ∀ i j, zz ω i j = zz ω j i := hw.spin_form.2.1
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [he i j])) hh
  rw [Bragg.expand]
  have hk := sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun i _ => one_pair (f i) (f j) (zz ω i j)
  simp only [sum_add_distrib,← Finset.mul_sum] at hk
  linarith only [hk,hh,ht]

end Surge

end Kondo
