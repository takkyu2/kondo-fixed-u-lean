module

public import Kondo.DrumWord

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

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

theorem Rates.diff (hr : Rates o A B p) (h : Trial o (k+n) F b) (hb : 0 ≤ b) :
    Trial o k (gain F A B n) (b*rise 7 k n*(n*p)) := by
  have hp := hr.nn
  induction n generalizing k with
  | zero =>
    intro W _ _
    simp [gain,Slab.nest]
  | succ n ih =>
    have hx : Trial o (k+1+n) F b := by rw [show k+1+n = k+(n+1) by omega];exact h
    have ht := rise_nn (by norm_num : (0:ℝ) ≤ 7) (k+1) n
    have hi := (ih hx).act (by positivity) hr.old (by norm_num)
    have hj := (hx.nest hb hr.new).act (by positivity) hr.change (by positivity)
    intro W he hl
    rw [gain_next]
    refine (abs_add_le _ _).trans ((add_le_add (hi W he hl) (hj W he hl)).trans_eq ?_)
    rw [rise_step]
    push_cast
    ring

theorem Trial.single (h : Trial o 1 F b) (i : V) (t : Bool) : |F (c o i t)| ≤ b*512 := by
  have hh := h [(false,i,t)] (by rfl) (by simp)
  rw [letters_one,List.length_singleton,pow_one] at hh
  exact hh

end Chrono

end Reduction

end Kondo
