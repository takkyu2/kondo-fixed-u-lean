module

public import Kondo.GaugeMap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {X Y : Type} {g u a dt s t : ℝ}
  {A B C D : Matrix X X ℝ} {e : GaugeMap X}

def fiberBlock (A : Matrix (Gas.Field X) (Gas.Field X) ℝ) (o v a b : Bool) : Matrix X X ℝ :=
  Matrix.of fun x y => A (o,x,a) (v,y,b)

variable [Fintype X] {H : Matrix (Gas.Field X) (Gas.Field X) ℝ}

theorem block_left (A : Matrix X X ℝ) (H : Matrix (Gas.Field X) (Gas.Field X) ℝ)
    (o v a b : Bool) : fiberBlock (conduit A * H) o v a b = A * fiberBlock H o v a b := by
  ext x y
  rw [fiberBlock,Matrix.of_apply,Matrix.mul_apply,conduit_apply]
  rfl

theorem block_right (A : Matrix X X ℝ) (H : Matrix (Gas.Field X) (Gas.Field X) ℝ)
    (o v a b : Bool) : fiberBlock (H * conduit A) o v a b = fiberBlock H o v a b * A := by
  ext x y
  simp [fiberBlock,Matrix.mul_apply,Gas.Field,Gas.Point,Fintype.sum_prod_type,conduit,mul_ite,ite_and]

theorem block_comm (h : ∀ o v a b, A * fiberBlock H o v a b = fiberBlock H o v a b * A) :
    H * conduit A = conduit A * H := by
  ext ⟨o,x,a⟩ ⟨v,y,b⟩
  have he := h o v a b
  rw [← block_left,← block_right] at he
  exact congrArg (fun M : Matrix X X ℝ => M x y) he.symm

end Reduction

end Kondo
