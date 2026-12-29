module

public import Kondo.ShellCycle
public import Kondo.MeshInverse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {m n : ℕ} {dt T s t r e a x : ℝ} {E : Levels (oneBody (cubeJ m))}

def cubeDist (x y : Cube m) : ℝ := ∑ b, (lapDist (x b) (y b):ℝ)
def cycleDist (dt : ℝ) (x y : Fin n) : ℝ := dt*(arc n x.val y.val : ℝ)
def meshDist (dt : ℝ) (x y : Fin n × Cube m) := cycleDist dt x.1 y.1 + cubeDist x.2 y.2

theorem cubeDist_sym (x y : Cube m) : cubeDist x y = cubeDist y x :=
  sum_congr rfl fun _ _ => congrArg Nat.cast (arc_sym _ _ _)

theorem cubeDist_tri (x y z : Cube m) :
    cubeDist x z ≤ cubeDist x y + cubeDist y z := by
  rw [cubeDist,cubeDist,cubeDist,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  exact_mod_cast lapDist_tri (x k) (y k) (z k)

theorem meshDist_pos (hd : 0 < dt) (x y : Fin n × Cube m) : 0 ≤ meshDist dt x y := by
  unfold meshDist cycleDist cubeDist
  positivity

theorem meshDist_diag (dt : ℝ) (x : Fin n × Cube m) : meshDist dt x x = 0 := by
  simp [meshDist,cycleDist,cubeDist,lapDist,arc_diag]

theorem meshDist_sym (dt : ℝ) (x y : Fin n × Cube m) :
    meshDist dt x y = meshDist dt y x := by
  rw [meshDist,meshDist,cubeDist_sym,cycleDist,cycleDist,arc_sym]

theorem meshDist_tri (hd : 0 < dt) (x y z : Fin n × Cube m) :
    meshDist dt x z ≤ meshDist dt x y + meshDist dt y z := by
  rw [meshDist,meshDist,meshDist,add_add_add_comm]
  refine add_le_add ?_ (cubeDist_tri _ _ _)
  rw [cycleDist,cycleDist,cycleDist,← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (arc_tri x.1.isLt y.1.isLt z.1.isLt)) hd.le

theorem meshDist_lip (hd : 0 < dt) (x y z : Fin n × Cube m) :
    |meshDist dt x y - meshDist dt x z| ≤ meshDist dt y z := by
  rw [abs_le]
  have h := meshDist_tri hd x z y
  rw [meshDist_sym dt z y] at h
  constructor <;> linarith only [h,meshDist_tri hd x y z]

theorem cubeDist_step (x : Cube m) (d : Axis × Bool) :
    cubeDist x (step x d) ≤ 1 := by
  rw [cubeDist,sum_eq_single d.1]
  · simp only [step,Pi.add_apply,delta,Pi.single_eq_same]
    split
    · exact_mod_cast lapDist_step (x d.1)
    rw [← sub_eq_add_neg]
    exact_mod_cast lapDist_back (x d.1)
  · intro b _ h
    simp [step,delta,h,lapDist,arc_diag]
  simp

theorem edge_lip (x y : Cube m) (h : cubeJ m x y ≠ 0) : cubeDist x y ≤ 1 := by
  by_contra hn
  apply h
  unfold cubeJ bonds
  apply sum_eq_zero
  intro d _
  have hd : step x d ≠ y := fun he => hn (he ▸ cubeDist_step x d)
  exact ite_eq_right hd

end Mesh

end Kondo
