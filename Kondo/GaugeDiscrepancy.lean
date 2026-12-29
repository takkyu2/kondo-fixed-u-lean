module

public import Kondo.GaugeOrbit
public import Kondo.GaugeSmooth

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

theorem pane_vec (dt l : ℝ) (f : Place m n → ℝ) (o a : Bool) (x : MeshBox m n) :
    (panes m n dt l *ᵥ f) (o,x,a) =
      (Mesh.cut (omega m n dt) l *ᵥ (fun y => f (o,y,a))) x := conduit_apply _ _ _

theorem pane_inversion [NeZero n] (hl : 0 < l) (hd : 0 < dt)
    (f : Place m n → ℝ) (j : Place m n) :
    let v := panes m n dt l *ᵥ f
    |v j + reverseFactor j.2.1 * v (reflectFields m n j)| ≤
      meshDist dt (0,0) j.2.1 * (24*l*‖f‖) := by
  rcases j with ⟨o,⟨i,x⟩,a⟩
  let g : MeshBox m n → ℝ := fun y => f (o,y,a)
  have hg : ‖g‖ ≤ ‖f‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y => norm_le_pi_norm f (o,y,a)
  dsimp only
  rw [pane_vec,reflect_apply,pane_vec]
  refine (cut_inversion hl hd g i x).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity))
    (meshDist_pos hd _ _)

theorem SymmetricFlow.duplicate [NeZero n] (h : SymmetricFlow E dt T V)
    (z : Detailed E n dt T) (o a : Bool) (f : Place m n → ℝ) :
    let w := unmarked (cables V)
    let i : Place m n := (o,(0,0),a)
    2 * ((w *ᵥ f) i) = ∑ j, w i j * (f j + reverseFactor j.2.1 * f (reflectFields m n j)) := by
  simp only [two_mul,Matrix.mulVec,dotProduct,mul_add,sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp (reflectFields m n)]
  refine sum_congr rfl fun j _ => ?_
  rw [h.reverse z]
  ring

end Reduction

end Kondo
