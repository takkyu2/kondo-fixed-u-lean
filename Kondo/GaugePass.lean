module

public import Kondo.GaugeLift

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

variable {r : Bool}

theorem Matches.pass (h : e.Matches A A) (r : Bool) (i j : Gas.Field X) :
    conduit A ((e.lift r).fields i) ((e.lift r).fields j) =
      (e.lift r).field i * (e.lift r).field j * conduit A i j := by
  rcases i with ⟨o,x,z⟩
  rcases j with ⟨v,y,w⟩
  simp only [lift_fields,lift_field,conduit,Matrix.of_apply,h x y,mul_ite,mul_zero]

theorem identity_pass [DecidableEq X] (e : GaugeMap X) (r : Bool) (i j : Gas.Field X) :
    identityRow _ ((e.lift r).fields i) ((e.lift r).fields j) =
      (e.lift r).field i * (e.lift r).field j * identityRow _ i j := by
  simp only [identityRow,(e.lift r).fields.injective.eq_iff]
  split
  · subst j
    rw [Warp.field_square,one_mul]
  rw [mul_zero]

theorem Matches.packet (h : e.Matches A (signBit r • A)) (dt : ℝ) (i j : Gas.Field X) :
    Reduction.packet dt A ((e.lift r).fields i) ((e.lift r).fields j) =
      (e.lift r).parity * (e.lift r).field i * (e.lift r).field j * Reduction.packet dt A i j := by
  rcases i with ⟨o,x,z⟩
  rcases j with ⟨v,y,w⟩
  cases o <;> cases v <;>
    simp [Reduction.packet,Gas.kernel,pairing,Gas.diagonalSpin,raw,h x y,h y x] <;>
    split <;> ring

end GaugeMap

end Reduction

end Kondo
