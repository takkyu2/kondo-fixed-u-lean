module

public import Kondo.SpreadBasic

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

variable {I J L : Type} [Fintype I] {G H : List I → ℝ} {C : I → I → ℝ}
  {W U : List (I → ℝ)} {x y : I → ℝ} {a b : ℝ} {R : J → I → ℝ} {M : List J}

theorem spread_skew (h : Skew G) : Skew (spread G) := by
  apply Flip.skew
  intro U x y W
  induction U generalizing G with
  | nil =>
    simp only [List.nil_append,spread_cons,Finset.mul_sum]
    rw [sum_comm,← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have he : (fun u => G (i::j::u)) = fun u => -1 * G (j::i::u) := by
      funext u
      rw [h.pair,neg_one_mul]
    rw [he,spread_mul (fun u => G (j::i::u))]
    ring
  | cons z U ih =>
    simp only [List.cons_append,spread_cons]
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [ih (G := fun u => G (i::u)) (h.tail [i]),mul_neg]

end Chrono

end Reduction

end Kondo
