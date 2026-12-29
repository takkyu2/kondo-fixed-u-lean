module

public import Kondo.RillMesh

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

open MeasureTheory

theorem near_trace {g : ℝ} (h : Clear z g n) (hn : 2 ≤ n) (t : Bool) (x y : V) :
    |z.electron (diagonalTape t x y) n - (z.g/4 * sg (axis 2) t)*z.traceLine x y n| ≤
      z.mass*g/2^78 := by
  rw [z.two_at hn,z.trace_eq hn,← z.leg_signal]
  exact h.response _ _

theorem Lab.physical (h : ∀ᶠ n in atTop, Clear z g (2*n)) (t : Bool) (x y : V) :
    |z.two t x y + (z.g/2 * sg (axis 2) t)*z.induced x y| ≤ g/2^78 := by
  have he := (((z.two_limit t x y).sub ((z.trace_limit x y).const_mul
    (z.g/4 * sg (axis 2) t))).comp twice_top).abs
  have hb : |z.mass * z.two t x y - z.g/4*sg (axis 2) t * (-2*z.mass*z.induced x y)| ≤
      z.mass*g/2^78 := by
    refine le_of_tendsto he ?_
    filter_upwards [h,eventually_gt_atTop 0] with n hn hg
    exact near_trace z hn (by omega) t x y
  have hk : z.mass*z.two t x y - z.g/4*sg (axis 2) t * (-2*z.mass*z.induced x y) =
      z.mass * (z.two t x y + z.g/2*sg (axis 2) t * z.induced x y) := by ring
  rw [hk,abs_mul,abs_of_pos z.mass_pos,mul_div_assoc] at hb
  exact (mul_le_mul_iff_right₀ z.mass_pos).mp hb

end Chrono

end Reduction

end Kondo
