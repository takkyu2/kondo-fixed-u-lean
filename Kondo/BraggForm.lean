module

public import Kondo.BraggPoisson

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

def contrast (s : Finset (Cube m)) (X : Cube m → ℝ) :=
  (∑ i ∈ s, X i) - (s.card:ℝ) * τ X

theorem test (s : Finset (Cube m)) (X : Cube m → ℝ) :
    ∑ i, loss (wave s) i * X i = contrast s X := by
  simp only [loss_eq,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    ← Finset.mul_sum,contrast,τ]
  rw [← sum_filter,show univ.filter (· ∈ s) = s by ext; simp]
  ring

theorem price (s : Finset (Cube m)) : contrast s (wave s) = cost s := by
  rw [contrast,τ,wave_mean,zero_div,mul_zero,sub_zero]
  unfold wave
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  rw [← Finset.mul_sum,mul_assoc,sq]
  rfl

theorem form (f : Cube m → ℝ) :
    (∑ i, ∑ j, (cubeJ m i j * (f i-f j))^2)/2 = ∑ i, loss f i * f i := by
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_rhs => rhs; unfold loss; simp only [Finset.sum_mul]; rw [sum_comm]
  simp only [loss,Finset.sum_mul,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [cube_symm i j]
  ring

theorem wave_energy (s : Finset (Cube m)) :
    (∑ i, ∑ j, (cubeJ m i j * (wave s i-wave s j))^2)/2 = cost s := by
  rw [form,test,price]

theorem cost_nn (s : Finset (Cube m)) : 0 ≤ cost s := by
  rw [← wave_energy]
  positivity

end Bragg

end Kondo
