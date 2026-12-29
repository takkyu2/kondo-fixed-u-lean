module

public import Kondo.EqualNotes

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas

variable {V I : Type}  {o : V → ℕ} {J : V → V → ℝ}
  {A B S : Op V} {T g u s t a b dt : ℝ} {m n : ℕ} {k : Fin n}
  {U : List (Gas.Field V)} {x y : Gas.Field V}

def tape (U : List (Gas.Field V)) (n : ℕ) : Script V n :=
  fun k => U.reverse[k.val]?

def stamped (hn : 0 < n) (r : ℕ) (x : Gas.Field V) :=
  whenAt (if h : r < n then ⟨r,h⟩ else ⟨0,hn⟩) x

theorem schedule_tape (hn : 0 < n) (hr : U.length ≤ n) :
    scheduled (tape U n) = sequenceOf (stamped hn) U := by
  rw [← rank_eq (stamped hn) hr]
  apply List.filterMap_congr
  intro k _
  have e : stamped hn k.val = whenAt (V := V) k := by
    funext x; simp [stamped,k.isLt]
  rw [e]; rfl

theorem schedule_length (hn : 0 < n) (hr : U.length ≤ n) :
    (scheduled (tape U n)).length = U.length := by
  rw [schedule_tape hn hr, sequence_length]

theorem schedule_pair (hn : 2 ≤ n) (x y : Gas.Field V) :
    scheduled (tape [x,y] n) =
      [whenAt ⟨1,by omega⟩ x, whenAt ⟨0,by omega⟩ y] := by
  rw [schedule_tape (by omega) (by simpa)]
  simp [sequence_cons,sequence_nil,stamped,show 0 < n by omega,show 1 < n by omega]

end Chrono

end Reduction

end Kondo
