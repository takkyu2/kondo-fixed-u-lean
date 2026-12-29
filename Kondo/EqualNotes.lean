module

public import Kondo.EqualTape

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

def rankList {D : Type} (F : ℕ → I → D) (U : List I) (n : ℕ) :=
  (List.finRange n).reverse.filterMap fun k => (U.reverse[k.val]?).map (F k.val)

theorem rank_succ {D : Type} (F : ℕ → I → D) (U : List I) (n : ℕ) :
    rankList F U (n+1) =
      ((U.reverse[n]?).map (F n)).toList ++ rankList F U n := by
  rw [rankList,List.finRange_succ_last,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.filterMap_cons,← List.map_reverse,List.filterMap_map]
  simp only [Fin.val_last,Function.comp_def,Fin.val_castSucc,rankList]
  cases (U.reverse[n]?).map (F n) <;> rfl

theorem rank_eq {D : Type} (F : ℕ → I → D) {U : List I} (hn : U.length ≤ n) :
    rankList F U n = sequenceOf F U := by
  induction n generalizing U with
  | zero =>
    have he : U = [] := List.length_eq_zero_iff.mp (by omega)
    subst U; rfl
  | succ n ih =>
    rw [rank_succ]
    by_cases h : U.length ≤ n
    · rw [List.getElem?_eq_none (by simpa using h : U.reverse.length ≤ n)]
      simpa using ih h
    cases U with
    | nil => simp at h
    | cons x U =>
      have he : U.length = n := by simp at hn h;omega
      have ht : rankList F (x::U) n = rankList F U n := by
        apply List.filterMap_congr
        intro k _
        rw [reverse_cons_before x U (by rw [he]; exact k.isLt)]
      rw [ht,ih he.le,← he,reverse_cons_at,sequence_cons]
      rfl

end Chrono

end Reduction

end Kondo
