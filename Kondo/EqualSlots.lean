module

public import Kondo.EqualMark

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

omit [Fintype V] in
theorem collapse_prod {D : Type} [Monoid D] (L : List I) (R : I → Option (Gas.Field V))
    (F : I → Option (Gas.Field V) → D) (h : ∀ i, F i none = 1) :
    (L.map (fun i => F i (R i))).prod =
      (L.filterMap fun i => (R i).map (fun x => F i (some x))).prod := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,List.filterMap_cons,ih]
    cases R i <;> simp [h]

def Lab.marchWord (U : List (Gas.Field V)) (t : ℝ) :=
  (sequenceOf (fun (k : ℕ) x => Slab.motion z.core (fieldOperator z.o (some x))
    ((k:ℝ)*t)) U).prod

theorem Lab.tape_eq (hr : U.length ≤ n) :
    backwards (fun i => Slab.motion z.core (z.play [] (tape U n) i)
      ((i.val:ℝ)*z.dt n)) (List.finRange n) = z.marchWord U (z.dt n) := by
  simp only [backwards,play_empty]
  unfold marchWord
  rw [← rank_eq _ hr]
  exact collapse_prod _ (tape U n) (fun i x =>
    Slab.motion z.core (fieldOperator z.o x) ((i.val:ℝ)*z.dt n))
    (fun i => motion_one _ _)

end Chrono

end Reduction

end Kondo
