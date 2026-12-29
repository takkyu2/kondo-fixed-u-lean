module

public import Kondo.OmitLayer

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

variable {X I : Type} {x : X} {f : Obs X} {T : Gas.Field X → I}
  {a b c d g u dt p t : ℝ} {Z : List X} {Y : List I} {C : I → I → ℝ}
  {A B H : Gas.State X Mark I}

theorem paid_vacuum (hd : 0 ≤ d)
    (h : ∀ W : List (Gas.Field X), |pf C (W.map T ++ Y)| ≤ d*p^W.length) :
    Uniform T Y p d (Gas.vacuum C) := by
  refine ⟨hd,fun a f hf W => ?_⟩
  change |f (blank _ _) * pf C _| ≤ _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (hf _) (h W) (abs_nonneg _) hf.pos

def removed (q : X → Bool) (Z : List X) : ℕ := (Z.filter fun x => !(q x)).length

theorem Uniform.delete (r : MildRow dt g u p) (hc : ∀ i j, C j i = -C i j)
    (h : Uniform T Y p d (Gas.vacuum C)) (q : X → Bool) (Z : List X) :
    Uniform T Y p ((1+dt*stepPrice p)^Z.length*d * removed q Z * (dt*stepPrice p))
      (expand T Z dt g u 0 C - expand T (Z.filter q) dt g u 0 C) := by
  induction Z with
  | nil => simp [removed,Uniform.zero]
  | cons x Z ih =>
    rw [List.filter_cons,advancing hc,List.length_cons,pow_succ']
    have hp := r.nnfee
    have hi := h.expansion r hc Z
    cases hq : q x with
    | true =>
      simp only [↓reduceIte,advancing hc,← map_sub,
        show removed q (x::Z) = removed q Z by simp [removed,hq]]
      exact (ih.swept r x).raise hp (le_of_eq (by ring))
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,
        show removed q (x::Z) = removed q Z + 1 by simp [removed,hq],Nat.cast_add,Nat.cast_one]
      rw [← sub_add_sub_cancel _ (expand T Z dt g u 0 C)]
      refine ((hi.change r x).add ih).raise hp ?_
      have ht := mul_nonneg r.nn (step_price_nn p)
      have hn := hi.1
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg (dt*stepPrice p)) hn)
        (show 0 ≤ (removed q Z:ℝ)+1 by positivity)]

end Chrono

end Reduction

end Kondo
