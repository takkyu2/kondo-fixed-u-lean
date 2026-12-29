module

public import Kondo.GaugeComm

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

variable {f : MeshBox m n → ℝ}

theorem gradient_cut (hl : 0 < l) (h : ‖R * green (omega m n dt) l‖ ≤ 12/l)
    (f : MeshBox m n → ℝ) (x : MeshBox m n) :
    |(R *ᵥ (Mesh.cut (omega m n dt) l *ᵥ f)) x| ≤ 12*l*‖f‖ := by
  rw [mulVec_mulVec,Mesh.cut,mul_smul_comm]
  apply (at_le _ _).trans
  apply (Matrix.linfty_opNorm_mulVec _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [scale_norm,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by field_simp)

theorem gradient_time (hl : 0 < l) (hd : 0 < dt) (f : MeshBox m n → ℝ) (x : Cube m) (i : Fin n) :
    let v := Mesh.cut (omega m n dt) l *ᵥ f
    |Mesh.wrap i * v (finRotate n i,x) - v (i,x)| ≤ dt * (12*l*‖f‖) := by
  have he := gradient_cut hl (om_gradient m n dt hl) f (i,x)
  rw [clockD,along_vec,deltaT,smul_mulVec,Pi.smul_apply,smul_eq_mul,sub_mulVec,Pi.sub_apply,
    one_mulVec,turn_vec,abs_mul,abs_of_pos (by positivity : 0 < 1/dt)] at he
  rw [one_div,inv_mul_le_iff₀ hd] at he
  exact he

theorem gradient_space (hl : 0 < l) (dt : ℝ) (f : MeshBox m n → ℝ)
    (i : Fin n) (x : Cube m) (d : Six) :
    let v := Mesh.cut (omega m n dt) l *ᵥ f
    |v (i,x) + v (i,straight x d)| ≤ 12*l*‖f‖ := by
  have he := gradient_cut hl (om_fold m n dt d hl) f (i,x)
  rw [across_vec,fold_vec] at he
  exact he

end Reduction

end Kondo
