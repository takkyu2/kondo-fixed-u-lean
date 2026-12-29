module

public import Kondo.PinchShift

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

variable (L : Levels A)

theorem level_loss (Y : Op V) (j : Config V) :
    L.rep (Yᵀ*Y) j j ≤
      L.rep (Yᵀ*blur L 0 Y) j j + L.rep ((comm A Y)ᵀ * comm A Y) j j / 4096 := by
  simp only [blur,L.rep_mul,L.rep_trans,Matrix.mul_apply,Matrix.transpose_apply,
    Lieb.paint_entry,Lieb.energy,sub_zero,Finset.sum_div,← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : 1 ≤ smooth (L.e i-L.e j) + (L.e i-L.e j)^2/4096 := by
    unfold smooth
    linarith [Real.add_one_le_exp (-((L.e i-L.e j)^2/4096))]
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (L.rep Y i j))]

theorem projected_loss (h : Commute P A) (hs : Pᵀ = P) (X : Op V) (j : Config V) :
    L.rep (P * (Xᵀ*X) * P) j j ≤ L.rep (P * (Xᵀ*blur L 0 X) * P) j j +
      L.rep (P * ((comm A X)ᵀ * comm A X) * P) j j / 4096 := by
  have he : comm A X * P = comm A (X*P) := by
    rw [comm,comm,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc X P,h.eq]
  rw [insert hs,insert hs,insert hs,he,← blur_right L h]
  exact level_loss L _ j

theorem mean_loss (ht : 0 < partitionQ A T true) (hc : Commute (selectQ V true) A) (X : Op V) :
    gibbs A T true (Xᵀ*X) ≤ gibbs A T true (Xᵀ * blur L 0 X) +
      gibbs A T true ((comm A X)ᵀ * comm A X) / 4096 := by
  rw [L.gibbs_eq,L.gibbs_eq,L.gibbs_eq,div_right_comm _ (partitionQ A T true),
    ← add_div]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_div_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (projected_loss L hc (select_t _) X j) (Real.exp_pos _).le

end Pinch

end Kondo
