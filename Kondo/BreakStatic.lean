module

public import Kondo.BreakSlope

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

variable {ω : Op V →ₗ[ℝ] ℝ}

def near (ω : Op V →ₗ[ℝ] ℝ) (r : ℝ) :=
  ∀ i, ∑ j ∈ univ.erase i, |zz ω i j| ≤ r

theorem near_of_test (h : ∀ w : V → ℝ, (∀ j, |w j| ≤ 1) → ∀ i,
    |ω (atSite i locZ * M w) - w i/4| ≤ a) : near ω a := by
  intro i
  let w := fun j => if j = i then (0:ℝ) else if 0 ≤ zz ω i j then 1 else -1
  have hw : ∀ j, |w j| ≤ 1 := by intro j;unfold w;split_ifs <;> norm_num
  have hh := h w hw i
  have hz : w i = 0 := by simp [w]
  rw [hz,zero_div,sub_zero] at hh
  apply le_trans _ ((le_abs_self _).trans hh)
  simp only [M,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  rw [← sum_erase_add univ (fun j => w j * ω (atSite i locZ * atSite j locZ)) (mem_univ i),hz,zero_mul,add_zero]
  apply le_of_eq
  refine sum_congr rfl fun j hj => ?_
  have hn := (mem_erase.mp hj).1
  change |zz ω i j| = w j * zz ω i j
  by_cases hd : 0 ≤ zz ω i j
  · simp [w,hn,hd,abs_of_nonneg]
  simp [w,hn,hd,abs_of_neg (not_le.mp hd)]

end Impulse

end Reduction

end Kondo
