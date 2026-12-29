module

public import Kondo.BraggBill

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

def wave (s : Finset (Cube m)) (i : Cube m) :=
  ∑ k, ((Cubic.Q k)⁻¹ * shape s k) * basis k i

def loss (f : Cube m → ℝ) (i : Cube m) :=
  ∑ j, cubeJ m i j ^ 2 * (f i - f j)

theorem loss_eq (s : Finset (Cube m)) (i : Cube m) :
    loss (wave s) i = (if i ∈ s then (1:ℝ) else 0) -
      (s.card:ℝ)/(Fintype.card (Cube m):ℝ) := by
  simp only [loss,wave,← sum_sub_distrib,← mul_sub,Finset.mul_sum]
  rw [sum_comm,← shape_pair,← dc s i]
  have hx (k : Cube m) : (∑ j, cubeJ m i j ^ 2 *
      ((Cubic.Q k)⁻¹ * shape s k * (basis k i - basis k j))) =
      shape s k * basis k i - if k=0 then shape s 0 * basis 0 i else 0 := by
    simp only [mul_left_comm (cubeJ m i _ ^ 2) ((Cubic.Q k)⁻¹ * shape s k),
      ← Finset.mul_sum,(near_eigen m).2.2]
    by_cases hk : k = 0
    · simp [hk]
    rw [ite_eq_right hk,sub_zero,mul_mul_mul_comm,inv_mul_cancel₀ (Q_pos hk).ne',one_mul]
  simp only [hx,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte]

theorem basis_mean {k : Cube m} (hk : k ≠ 0) : ∑ i, basis k i = 0 := by
  have he := basis_rows k 0
  have hf (i : Cube m) : basis 0 i = 1/Real.sqrt (Fintype.card (Cube m):ℝ) := by
    simp [basis,si,co,char_symm 0]
  simp only [hf,← Finset.sum_mul,ite_eq_right hk] at he
  exact (mul_eq_zero.mp he).resolve_right (by positivity)

theorem wave_mean (s : Finset (Cube m)) : ∑ i, wave s i = 0 := by
  unfold wave
  rw [sum_comm]
  refine sum_eq_zero (fun k _ => ?_)
  rw [← Finset.mul_sum]
  by_cases hk : k = 0
  · simp [hk]
  rw [basis_mean hk,mul_zero]

end Bragg

end Kondo
