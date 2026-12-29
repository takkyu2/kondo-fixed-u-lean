module

public import Kondo.GaugeForward
public import Kondo.GaugeSpatial
public import Kondo.GaugeGradient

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

theorem cut_inversion [NeZero n] (hl : 0 < l) (hd : 0 < dt) (f : MeshBox m n → ℝ)
    (i : Fin n) (x : Cube m) :
    let v := Mesh.cut (omega m n dt) l *ᵥ f
    |v (i,x) + Mesh.wrap i.rev * cubeColor x * v (opposite i,-x)| ≤
      meshDist dt (0,0) (i,x) * (24*l*‖f‖) := by
  let v := Mesh.cut (omega m n dt) l *ᵥ f
  have ht := discrepancy_le (f:=fun k => v (k,x)) (gradient_time hl hd f x) i
  have hs := folded_zero (f:=fun y => v (opposite i,y)) (gradient_space hl dt f (opposite i)) x
  have he : v (i,x) + Mesh.wrap i.rev * cubeColor x * v (opposite i,-x) =
      discrepancy (fun k => v (k,x)) i -
        Mesh.wrap i.rev * (v (opposite i,x) - cubeColor x * v (opposite i,-x)) := by
    unfold discrepancy
    ring
  dsimp only
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,Warp.abs_eq_one ((_root_.sq _).symm.trans (wrap_sq _)),one_mul]
  refine (add_le_add ht hs).trans ?_
  simp only [meshDist,cycleDist,Fin.val_zero]
  have hx : 0 ≤ cubeDist 0 x := by unfold cubeDist; positivity
  linarith only [show 0 ≤ cubeDist 0 x * (l*‖f‖) by positivity]

end Reduction

end Kondo
