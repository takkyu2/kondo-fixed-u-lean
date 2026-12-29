module

public import Kondo.PauliFixed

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

theorem mirror_packet (d : Bool) (dt : ℝ) (C : Matrix X X ℝ) (i j : Gas.Field X) :
    packet dt C ((pauliWarp X d).fields i) ((pauliWarp X d).fields j) =
      (pauliWarp X d).parity * (pauliWarp X d).field i * (pauliWarp X d).field j *
        packet dt C i j := by
  rcases i with ⟨o,x,b⟩
  rcases j with ⟨v,y,c⟩
  cases d <;> cases b <;> cases c <;> simp [packet,kernel,pairing,diagonalSpin]

theorem mirror_wire (d : Bool) (U : Matrix X X ℝ) (i j : Gas.Field X) :
    conduit U ((pauliWarp X d).fields i) ((pauliWarp X d).fields j) =
      (pauliWarp X d).field i * (pauliWarp X d).field j * conduit U i j := by
  rcases i with ⟨o,x,b⟩
  rcases j with ⟨v,y,c⟩
  cases d <;> cases b <;> cases c <;> simp [conduit]

theorem mirror_id [DecidableEq X] (d : Bool) (i j : Gas.Field X) :
    identityRow _ ((pauliWarp X d).fields i) ((pauliWarp X d).fields j) =
      (pauliWarp X d).field i * (pauliWarp X d).field j * identityRow _ i j := by
  simp only [identityRow,Equiv.apply_eq_iff_eq]
  split
  · subst j; simp
  simp

open Kondo.DOS

theorem mirror_microscopic {m n : ℕ} (E : Levels (oneBody (cubeJ m))) (dt T : ℝ)
    (d : Bool) : Microscopic E dt T (pauliWarp (MeshBox m n) d) := by
  constructor
  · intro g u
    exact ⟨mirror_packet d _ _,mirror_id d,fun _ _ => rfl,pauli_fixed _ _ _⟩
  intro s _
  refine ⟨mirror_packet d _ _,mirror_wire d _,fun _ _ => rfl,?_⟩
  apply Warp.fixed_of
  intro i l
  simp

end Reduction

end Kondo
