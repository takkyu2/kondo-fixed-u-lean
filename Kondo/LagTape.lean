module

public import Kondo.LagSpool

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

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

variable {E : Levels (oneBody J)} (z : Lab V) {x y : V} {l : Fin n}

theorem Lab.entry_forward (hl : l.val < k.val) (i j : V) :
    z.entry n (k,i) (l,j) =
      wave z.E z.T j i (stampTime (z.dt n) k - stampTime (z.dt n) l) := by
  have hh : clock (rowStep z.T n) (l,j) < clock (rowStep z.T n) (k,i) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hl) (z.pos (lt_of_le_of_lt (Nat.zero_le _) k.isLt))
  have hn : ((k,i) : Slot V n) ≠ (l,j) := by rintro h; exact (ne_of_lt hh) (by rw [h])
  simp only [clock] at hh
  simp only [entry,Pi.sub_apply,onGrid,freeGrid,reverseHalf,
    ite_eq_right hn,sub_zero,wave,flight,stampTime,dt,clock]
  refine sum_congr rfl fun v _ => ?_
  rw [neg_sub]
  erw [ite_eq_left hh]
  ring

theorem Lab.entry_reverse (hl : l.val < k.val) (i j : V) :
    z.entry n (l,i) (k,j) =
      -wave z.E z.T i j (1/z.T - (stampTime (z.dt n) k - stampTime (z.dt n) l)) := by
  have hh : clock (rowStep z.T n) (l,i) < clock (rowStep z.T n) (k,j) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hl) (z.pos (lt_of_le_of_lt (Nat.zero_le _) k.isLt))
  have hn : ((l,i) : Slot V n) ≠ (k,j) := by rintro h; exact (ne_of_lt hh) (by rw [h])
  simp only [clock] at hh
  simp only [entry,Pi.sub_apply,onGrid,freeGrid,
    reverseHalf,ite_eq_right hn,sub_zero,wave,flight_reverse z.temp,stampTime,dt,
    clock,← sum_neg_distrib]
  refine sum_congr rfl fun _ _ => ?_
  erw [ite_eq_right (not_lt_of_ge hh.le)]
  ring

end Chrono

end Reduction

end Kondo
