module

public import Kondo.ShoreWeight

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

theorem expansion_square (ω : Op V →ₗ[ℝ] ℝ) (f : V → ℝ) :
    ω (M f*M f) = ∑ i, ∑ j, f i*f j*zz ω i j := by
  rw [M,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,
    map_smul,smul_eq_mul,zz,mul_assoc]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem near.square [dv : DecidableEq V] (h : near ω r) (hω : State ω) (f : V → ℝ) :
    |ω (M f*M f) - (∑ i, f i^2)/4| ≤ r * ∑ i, f i^2 := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have he (i : V) :
      (∑ j, f i*f j*zz ω i j) - f i^2/4 = ∑ j, f i*f j*links ω i j := by
    rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add univ (fun j => f i*f j*links ω i j) (mem_univ i)]
    rw [hω.zz_self,show links ω i i = 0 by simp [links],mul_zero,add_zero,
      show f i*f i*(1/4) = f i^2/4 by ring,add_sub_cancel_right]
    exact sum_congr rfl fun j hj => by rw [links,ite_eq_right (mem_erase.mp hj).1]
  rw [expansion_square,Finset.sum_div,← sum_sub_distrib]
  simp only [he]
  exact h.quadratic hω f

end Impulse

end Reduction

end Kondo
