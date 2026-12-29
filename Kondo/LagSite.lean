module

public import Kondo.LagList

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

def stampTime (dt : ℝ) (k : Fin n) := (k.val:ℝ)*dt

theorem stamp_nn (hd : 0 < dt) (k : Fin n) : 0 ≤ stampTime dt k := by
  unfold stampTime;positivity

theorem stamp_lt (hd : 0 < dt) (he : (n:ℝ)*dt = 1/T) (k : Fin n) :
    stampTime dt k < 1/T := by
  rw [← he]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt) hd

theorem Slow.freeze {z : Lab V} (h : Slow z g) (hn : 0 < n)
    (hm : MildRow (z.dt n) z.g z.u 4) (k : Fin n) (i : V) :
    |z.value [((k,i),2)] [] - 2*z.mass*z.staticPair i| ≤ z.estimate 1 n +
      8*z.mass*g*delay z.T (stampTime (z.dt n) k) := by
  have hh := h.bound (stamp_nn (z.pos hn) k) (stamp_lt (z.pos hn) (step_exact z.T hn) k).le i
  have hp := z.mass_pos
  refine (abs_sub_le _ (2*z.mass*z.markedTime i (stampTime (z.dt n) k)) _).trans
    (add_le_add (z.mark_error hn hm k i) ?_)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*z.mass)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*z.mass)).trans_eq (by ring)

end Chrono

end Reduction

end Kondo
