module

public import Kondo.PauliShell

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

def pauliPair (x : X) (a : Dir) : VertexPoly X :=
  ∑ b : Bool, Finsupp.single ([],[(true,x,Gas.flip (axis a) b),(false,x,b)])
    (sg (axis a) b)

def reflectPair (d : Bool) (a : Dir) (A : VertexPoly X) :=
  pauliChar d (axis a) • (pauliWarp X d).turn A

theorem reflect_initial (d : Bool) (x : X) (a : Dir) :
    reflectPair d a (pauliPair x a) = pauliPair x a := by
  apply evalF_ext
  intro l
  simp only [reflectPair,pauliPair,evalF_scale,Warp.turn_eval,evalF_sum,evalF_single,
    Warp.twist,Warp.phase,Warp.key_apply,List.map_cons,List.map_nil,
    Warp.signs_cons,Warp.signs_nil,mirror_index,mirror_sign,mirror_parity,
    mul_one,one_mul,one_pow,mul_sum,← flip_xor]
  let e : Equiv.Perm Bool :=
    ⟨fun t => d ^^ t,fun t => d ^^ t,by intro z; cases d <;> cases z <;> rfl,
      by intro z; cases d <;> cases z <;> rfl⟩
  refine Fintype.sum_equiv e _ _ ?_
  intro b
  have he : sg (axis a) (d ^^ b) = signBit (!d && b) *
      (sg (axis a) b * (pauliChar d (axis a) * signBit (!d && Gas.flip (axis a) b))) :=
    rotate_xor false b d a
  rw [show e b = (d ^^ b) from rfl,he]
  ring

theorem pauli_sector (x : X) (a : Dir) : InSector 0 (pauliPair x a) :=
  by
    apply InSector.sum
    intro b _
    apply sector_single
    norm_num

variable [Fintype I] [Fintype M]

theorem Exact.twist_pair (h : Exact C U (joined dt C V) A B)
    (hf : F.Fits C U H V) (ho : ∀ i, InSector 1 (V i)) (r : ℝ) :
    Exact C U (joined dt C V) (r • F.turn A) (r • F.turn B) := by
  intro G hg
  have ht := h _ (hf.step ho hg)
  rw [Warp.pull_boundary,Warp.pull_sample] at ht
  rw [evalF_scale,evalF_scale,Warp.turn_eval,Warp.turn_eval,ht]

end Reduction

end Kondo
