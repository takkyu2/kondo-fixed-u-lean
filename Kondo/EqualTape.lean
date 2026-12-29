module

public import Kondo.RetreatFirst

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

variable {V I : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B S : Op V} {T g u s t a b dt : ℝ} {m n : ℕ} {k : Fin n}
  {U : List (Gas.Field V)} {x y : Gas.Field V} (z : Lab V)

def sequenceOf {D : Type} (F : ℕ → I → D) (U : List I) : List D :=
  List.rec (motive := fun _ => List D) [] (fun x W L => F W.length x :: L) U

theorem sequence_cons {D : Type} (F : ℕ → I → D) (x : I) (U : List I) :
    sequenceOf F (x::U) = F U.length x :: sequenceOf F U := rfl

theorem sequence_nil {D : Type} (F : ℕ → I → D) :
    sequenceOf F [] = [] := rfl

theorem sequence_length {D : Type} (F : ℕ → I → D) (U : List I) :
    (sequenceOf F U).length = U.length := by
  induction U with
  | nil => rfl
  | cons x U ih => rw [sequence_cons,List.length_cons,ih,List.length_cons]

theorem reverse_cons_at (x : I) (U : List I) :
    (x::U).reverse[U.length]? = some x := by
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

theorem reverse_cons_before (x : I) (U : List I) {k : ℕ} (h : k < U.length) :
    (x::U).reverse[k]? = U.reverse[k]? := by
  rw [List.reverse_cons,List.getElem?_append_left (by simpa)]

end Chrono

end Reduction

end Kondo
