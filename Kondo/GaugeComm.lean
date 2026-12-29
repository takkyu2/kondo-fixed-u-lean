module

public import Kondo.GaugeStation
public import Kondo.GaugeTiming
public import Kondo.GaugeStride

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

theorem SymmetricFlow.comm (h : SymmetricFlow E dt T V) (z : Detailed E n dt T)
    (l : ℝ) (hl : 0 < l) :
    unmarked (cables V) * panes m n dt l = panes m n dt l * unmarked (cables V) := by
  apply block_comm
  intro o v a b
  have hc := (h.even (clock_proper z) o v a b).comm
  have hs := fun d => (h.even (stride_proper E n dt T d) o v a b).comm
  have he : omega m n dt * fiberBlock (unmarked (cables V)) o v a b =
      fiberBlock (unmarked (cables V)) o v a b * omega m n dt := by
    rw [omega,Mesh.merge,add_mul,mul_add,lap_spin_comm hc dt,across_spin_comm hs]
  rw [Mesh.cut,smul_mul_assoc,mul_smul_comm,(om_peak _ _ _).comm hl he.symm]

theorem SymmetricFlow.smooth (h : SymmetricFlow E dt T V)
    (he : e.Proper false E dt T) (hl : 0 < l) (o a : Bool) (x : MeshBox m n) :
    let A := unmarked (cables V) * panes m n dt l
    (∑ j, |A (o,e.perm x,a) j|) = ∑ j, |A (o,x,a) j| := by
  let f := e.lift false
  have hw := h.lift he
  have hp := (he.energy.cut (om_peak m n dt) hl).pass false
  have hf (i j : Place m n) :
      (unmarked (cables V) * panes m n dt l) (f.fields i) (f.fields j) =
      f.field i * f.field j * (unmarked (cables V) * panes m n dt l) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp f.fields,mul_sum]
    apply sum_congr rfl
    intro k _
    have hk : f.parity = 1 := rfl
    rw [Warp.bare_at hw,hk,one_mul,panes,hp]
    change f.field i * f.field k * _ * (f.field k * f.field j * _) = _
    linear_combination f.field i * f.field j * unmarked (cables V) i k *
      conduit (Mesh.cut (omega m n dt) l) k j * f.field_square k
  dsimp only
  rw [← Equiv.sum_comp f.fields]
  refine sum_congr rfl fun j _ => ?_
  change |(unmarked (cables V) * panes m n dt l) (f.fields (o,x,a)) (f.fields j)| = _
  rw [hf,abs_mul,abs_mul,Warp.abs_eq_one (f.field_square _),
    Warp.abs_eq_one (f.field_square _),one_mul,one_mul]

end Reduction

end Kondo
