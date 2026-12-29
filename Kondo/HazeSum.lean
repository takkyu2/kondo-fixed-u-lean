module

public import Kondo.HazeArc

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

open Kondo.Gas

variable {I V : Type} [Fintype I] [Fintype V] {A B Z : Matrix I I ℝ}
  {a b c d e dt s t T : ℝ} {m n : ℕ} {E : Levels (oneBody (cubeJ m))}

def dropAt (a : ℝ) (i : ℕ) := (1+a*i)⁻¹

theorem drop_nn (ha : 0 < a) (i : ℕ) : 0 ≤ dropAt a i := by unfold dropAt;positivity

theorem drop_step (ha : 0 < a) (hu : a ≤ 1) (i : ℕ) :
    (dropAt a i)^2 ≤ (2/a) * (dropAt a i - dropAt a (i+1)) := by
  have hh : 1+a*((i:ℝ)+1)=1+a*i+a := by ring
  unfold dropAt
  rw [Nat.cast_add,Nat.cast_one,hh]
  generalize hx : (1:ℝ)+a*i = x
  have h1 : 1 ≤ x := hx ▸ le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le h1
  field_simp
  nlinarith only [hu,h1,mul_le_mul_of_nonneg_left (hu.trans h1) ha.le]

theorem drop_sum (ha : 0 < a) (hu : a ≤ 1) (n : ℕ) :
    ∑ i ∈ range n, (dropAt a i)^2 ≤ 2/a := by
  refine (sum_le_sum (fun i _ => drop_step ha hu i)).trans ?_
  rw [← Finset.mul_sum,sum_range_sub',show dropAt a 0 = 1 by simp [dropAt]]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (drop_nn ha _))

end Chrono

end Reduction

end Kondo
