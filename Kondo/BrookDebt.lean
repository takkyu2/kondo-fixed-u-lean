module

public import Kondo.RillMixed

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

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

structure InverseRow (E : Levels (oneBody J)) : Prop where
  gap : ∀ k, E.e k ≠ 0
  debt : ∀ x, ∑ k, (E.e k ^ 2)⁻¹ * E.U x k ^ 2 ≤ 5/3

theorem cube_debt {m : ℕ} (E : Levels (oneBody (cubeJ m))) (x : Cube m) :
    ∑ k, (E.e k ^ 2)⁻¹ * E.U x k ^ 2 ≤ 5/3 := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => |E.e j|) ⟨x,mem_univ _⟩
  have hh := cube_inverse_bound E x (half_pos (abs_pos.mpr (no_zero E i)))
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 5/4))).trans_eq
    (by norm_num)
  rw [DOS.qRow,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hk := sq_pos_of_ne_zero (no_zero E k)
  have hv := pow_le_pow_left₀ (abs_nonneg _) (hi k (mem_univ _)) 2
  rw [sq_abs,sq_abs] at hv
  rw [div_pow,sq_abs,← one_div,← div_eq_mul_inv,div_le_div_iff₀ hk (by positivity)]
  linarith only [hv]

end Chrono

end Reduction

end Kondo
