module

public import Kondo.GaugeReverse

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

variable {B : ℝ} {f : Fin n → ℝ}

theorem forward (h : ∀ i, |Mesh.wrap i * f (finRotate n i) - f i| ≤ B) (i : Fin n) :
    |discrepancy f i| ≤ i.val * (2*B) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => simp [discrepancy_zero]
    | succ t ih =>
      have ht : finRotate (k+1) t.castSucc = t.succ := by
        rw [Fin.ext_iff,next_val,Fin.val_succ,Fin.val_castSucc]
        split <;> omega
      have ho : opposite t.succ = t.castSucc.rev := by
        rw [Fin.ext_iff,opposite_val,Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
        split <;> omega
      have hw : Mesh.wrap t.castSucc = 1 := by
        rw [Mesh.wrap,Fin.val_castSucc,ite_eq_right (by omega)]
      have hv : Mesh.wrap t.succ.rev = 1 := by
        rw [Mesh.wrap,Fin.val_rev,Fin.val_succ,ite_eq_right (by omega)]
      have h₁ := h t.castSucc
      rw [ht,hw,one_mul] at h₁
      have h₂ := h t.castSucc.rev
      rw [discrepancy,ho,hv,one_mul,Fin.val_succ,Nat.cast_add,Nat.cast_one]
      rw [discrepancy,opposite,Fin.val_castSucc] at ih
      rw [abs_le] at h₁ h₂ ih ⊢
      constructor <;> linarith only [h₁,h₂,ih]

theorem discrepancy_le (h : ∀ i, |Mesh.wrap i * f (finRotate n i) - f i| ≤ B) (i : Fin n) :
    |discrepancy f i| ≤ (Mesh.arc n 0 i.val : ℝ) * (2*B) := by
  have he : Mesh.arc n 0 i.val = min i.val (n-i.val) := by unfold Mesh.arc; omega
  rw [he]
  by_cases hi : i.val ≤ n-i.val
  · rw [min_eq_left hi]
    exact forward h i
  have hh : i.val ≠ 0 := by omega
  rw [min_eq_right (le_of_not_ge hi),← discrepancy_eq f i hh]
  simpa only [opposite_val,ite_eq_right hh] using forward h (opposite i)

end Reduction

end Kondo
