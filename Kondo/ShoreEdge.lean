module

public import Kondo.ShoreCorrelation

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

variable {ω : Op V →ₗ[ℝ] ℝ} {r : ℝ} {i j : V}

def links (ω : Op V →ₗ[ℝ] ℝ) (i j : V) := if j = i then 0 else zz ω i j

theorem near.links_le (h : near ω r) (i : V) : ∑ j, |links ω i j| ≤ r := by
  rw [← sum_erase_add _ _ (mem_univ i),show links ω i i = 0 by simp [links],abs_zero,add_zero]
  refine le_trans (le_of_eq ?_) (h i)
  exact sum_congr rfl fun j hj => by rw [links,ite_eq_right (mem_erase.mp hj).1]

theorem links_symm (hω : State ω) (i j : V) : links ω j i = links ω i j := by
  by_cases he : i = j
  · subst j; rfl
  rw [links,links,ite_eq_right he,ite_eq_right (Ne.symm he)]
  have hh := hω.2.1 (atSite i locZ * atSite j locZ)
  rw [transpose_mul,lift_transpose,lift_transpose,z_trans] at hh
  exact hh

theorem near.row (h : near ω r) (hω : State ω) (i : V) :
    ∑ j, |zz ω i j| ≤ 1/4 + r := by
  rw [← sum_erase_add _ _ (mem_univ i),hω.zz_self,abs_of_pos (by norm_num : (0:ℝ)<1/4),add_comm]
  exact add_le_add le_rfl (h i)

end Impulse

end Reduction

end Kondo
