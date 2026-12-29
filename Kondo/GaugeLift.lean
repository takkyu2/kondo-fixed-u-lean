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

namespace GaugeMap

def lift (e : GaugeMap X) (r : Bool) : Warp (Gas.Field X) (Token X) :=
  ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr e.perm (Equiv.refl _)),
    Equiv.prodCongr e.perm (Equiv.refl _),fun i => decide (e.sign i.2.1 = -1),fun _ => r,r⟩

@[simp] theorem lift_field (e : GaugeMap X) (r : Bool) (i : Gas.Field X) :
    (e.lift r).field i = e.sign i.2.1 := by
  have h := e.sq i.2.1
  rcases sq_eq_one_iff.mp (show e.sign i.2.1 ^ 2 = 1 from (_root_.sq _).trans h) with h'|h' <;>
    norm_num [Warp.field,lift,h']

@[simp] theorem lift_fields (e : GaugeMap X) (r : Bool) (o z : Bool) (x : X) :
    (e.lift r).fields (o,x,z) = (o,e.perm x,z) := rfl

@[simp] theorem lift_tag (e : GaugeMap X) (r : Bool) (x : Token X) :
    (e.lift r).tag x = signBit r := rfl

@[simp] theorem lift_marks (e : GaugeMap X) (r : Bool) (x : X) (a : Gas.Dir) :
    (e.lift r).marks (x,a) = (e.perm x,a) := rfl

@[simp] theorem lift_parity (e : GaugeMap X) (r : Bool) :
    (e.lift r).parity = signBit r := rfl

theorem interaction_fixed (e : GaugeMap X) (r : Bool) (g u : ℝ) :
    (e.lift r).act (interaction g u) = interaction g u := by
  apply Warp.fixed_of
  rintro ⟨o,x,z⟩ f
  simp only [lift_fields,interaction,coupling,hubbard,cubicWord,evalF_add,evalF_sum,evalF_single,
    Warp.root,Warp.twist,Warp.phase,Warp.key_apply,List.map_cons,List.map_nil,List.length_cons,
    List.length_nil,Warp.signs_cons,Warp.signs_nil,lift_field,lift_parity,lift_marks,lift_tag,
    mul_one,one_mul,mul_add,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a _
    ring_nf
    rw [_root_.sq,sign_square,_root_.sq,e.sq,mul_one,mul_one]
  ring_nf
  rw [_root_.sq,sign_square,show e.sign x^4 = 1 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,_root_.sq (e.sign x),e.sq,one_pow],mul_one,mul_one]

end GaugeMap

end Reduction

end Kondo
