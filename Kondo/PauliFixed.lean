module

public import Kondo.PauliMirror

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I M : Type} {a : Dir} {d e : Bool} {x : X} {g u dt s q δ r : ℝ}
  {C U H : I → I → ℝ} {V P Q : I → Poly I M} {A B L : Poly I M} {k : Key I M}
  {F : Warp I M} {l : List (Token X)}

@[simp] theorem mirror_index (o b d : Bool) (x : X) :
    (pauliWarp X d).fields (o,x,b) = (o,x,d ^^ b) := rfl
@[simp] theorem mirror_sign (o b d : Bool) (x : X) :
    (pauliWarp X d).field (o,x,b) = signBit (!d && b) := rfl
@[simp] theorem mirror_tag (x : X) (a : Dir) (d : Bool) :
    (pauliWarp X d).tag (x,a) = pauliChar d (axis a) := rfl
@[simp] theorem mirror_mark (x : Token X) (d : Bool) :
    (pauliWarp X d).marks x = x := rfl
@[simp] theorem mirror_parity (d : Bool) : (pauliWarp X d).parity = 1 := rfl

theorem flip_xor (d b : Bool) (p : Gas.Tag) : Gas.flip p (d ^^ b) = (d ^^ Gas.flip p b) := by
  unfold Gas.flip
  split <;> simp

theorem rotate_xor (o b d : Bool) (a : Dir) :
    rotate o a (d ^^ b) = signBit (!d && b) *
      (rotate o a b * (pauliChar d (axis a) * signBit (!d && Gas.flip (axis a) b))) := by
  cases o <;> cases d <;> cases b <;> fin_cases a <;> norm_num [pauliChar,mirrorBit,rotate,sg,Gas.flip,axis]

theorem pauli_fixed (d : Bool) (g u : ℝ) :
    (pauliWarp X d).act (interaction g u) = interaction g u := by
  apply Warp.fixed_of
  rintro ⟨o,x,b⟩ f
  simp only [interaction,coupling,hubbard,cubicWord,evalF_add,evalF_sum,evalF_single,
    Warp.root,Warp.twist,Warp.phase,Warp.key_apply,List.map_cons,List.map_nil,List.length_cons,
    List.length_nil,Warp.signs_cons,Warp.signs_nil,mirror_index,mirror_sign,mirror_parity,
    mirror_mark,mirror_tag,mul_one,one_mul,mul_add,mul_sum,one_pow,flip_xor]
  congr 1
  · apply sum_congr rfl
    intro a _
    rw [rotate_xor]
    ring
  cases d <;> cases b <;> simp

end Reduction

end Kondo
