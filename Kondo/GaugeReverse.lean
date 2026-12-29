module

public import Kondo.GaugeClock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}
open GaugeMap Conduct
variable {R : Matrix (MeshBox m n) (MeshBox m n) ℝ}

def opposite (i : Fin n) := finRotate n i.rev

theorem opposite_val (i : Fin n) : (opposite i).val = if i.val = 0 then 0 else n-i.val := by
  rw [opposite,next_val,Fin.val_rev]
  split_ifs <;> omega

theorem opposite_inv (i : Fin n) : opposite (opposite i) = i := by
  rw [Fin.ext_iff,opposite_val,opposite_val]
  split_ifs <;> omega

def discrepancy (f : Fin n → ℝ) (i : Fin n) := f i + Mesh.wrap i.rev * f (opposite i)

theorem discrepancy_eq (f : Fin n → ℝ) (i : Fin n) (hi : i.val ≠ 0) :
    discrepancy f (opposite i) = discrepancy f i := by
  have hj : (opposite i).val ≠ 0 := by rw [opposite_val]; split <;> omega
  have hw (k : Fin n) (hk : k.val ≠ 0) : Mesh.wrap k.rev = 1 := by
    rw [Mesh.wrap,Fin.val_rev,ite_eq_right (by omega)]
  rw [discrepancy,discrepancy,opposite_inv,hw i hi,hw _ hj,one_mul,one_mul,add_comm]

theorem discrepancy_zero [NeZero n] (f : Fin n → ℝ) : discrepancy f 0 = 0 := by
  have h : opposite (0:Fin n) = 0 := by rw [Fin.ext_iff,opposite_val]; simp
  rw [discrepancy,h,Mesh.wrap,Fin.val_rev,Fin.val_zero,ite_eq_left (by have := NeZero.ne n; omega)]
  ring

end Reduction

end Kondo
