module

public import Kondo.GaugeForward
public import Kondo.GaugeSpatial
public import Kondo.GaugeRows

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

def reverseSite (x : MeshBox m n) := (opposite x.1,-x.2)
def reverseFactor (x : MeshBox m n) := Mesh.wrap x.1.rev * cubeColor x.2

def reflectFields (m n : ℕ) : Equiv.Perm (Place m n) :=
  let e := (mirror n).pair (checker m)
  let f := (clock n).pair (GaugeMap.id (Cube m))
  (e.lift true).fields.trans (f.lift false).fields

theorem reflect_apply (o a : Bool) (x : MeshBox m n) :
    reflectFields m n (o,x,a) = (o,reverseSite x,a) := rfl

theorem SymmetricFlow.reverse [NeZero n] (h : SymmetricFlow E dt T V) (z : Detailed E n dt T)
    (o a : Bool) (j : Place m n) :
    unmarked (cables V) (o,(0,0),a) (reflectFields m n j) =
      reverseFactor j.2.1 * unmarked (cables V) (o,(0,0),a) j := by
  rcases j with ⟨v,⟨k,x⟩,b⟩
  have hu := h.bare (mirror_proper E n dt T) o v a b (0,0) (k,x)
  have ht := h.bare (clock_proper z) o v a b ((0:Fin n).rev,0) (k.rev,-x)
  have he : finRotate n (0:Fin n).rev = 0 := by
    change opposite (0:Fin n) = 0
    rw [Fin.ext_iff,opposite_val]; simp
  have hw : Mesh.wrap (0:Fin n).rev = -1 := by
    rw [Mesh.wrap,Fin.val_rev,Fin.val_zero,ite_eq_left (by have := NeZero.ne n; omega)]
  simp only [pair,Equiv.prodCongr_apply,Prod.map_apply,mirror,checker,clock,GaugeMap.id,
    Equiv.coe_fn_mk,Equiv.neg_apply,Equiv.refl_apply,neg_zero,he,hw,color_zero,one_mul,mul_one,
    sign_true,sign_false] at hu ht
  rw [hu] at ht
  rw [reflect_apply]
  change unmarked (cables V) (o,(0,0),a) (v,(finRotate n k.rev,-x),b) =
    Mesh.wrap k.rev * cubeColor x * _
  rw [ht]
  ring

end Reduction

end Kondo
