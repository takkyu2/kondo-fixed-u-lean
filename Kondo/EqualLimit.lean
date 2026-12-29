module

public import Kondo.EqualOp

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

theorem Lab.equal_point {q : ℝ} (hn : 0 < n) (hr : U.length ≤ n)
    (h : Safe q 1 (2*z.mass) 512 (z.value (n := n))) (he : U.length % 2 = 0) :
    |z.electron U n| ≤ 2*z.mass * ratio q 1 * 512^U.length := by
  have hh := schedule_length hn hr
  have hf := h.2 (scheduled (tape U n)) (by rw [hh]; exact he)
  rw [hh] at hf
  exact hf

theorem Lab.equal_bound {q : ℝ}
    (h : ∀ᶠ n in atTop, Safe q 1 (2*z.mass) 512 (z.value (n := 2*n)))
    (he : U.length % 2 = 0) :
    |gibbs z.core z.T false (letters z.o U * z.S)| ≤ 2 * ratio q 1 * 512^U.length := by
  have hz := ((z.equal_time he).comp twice_top).abs
  rw [abs_mul,abs_of_pos z.mass_pos] at hz
  apply (mul_le_mul_iff_right₀ z.mass_pos).mp
  rw [← mul_assoc,← mul_assoc,mul_comm z.mass 2]
  refine le_of_tendsto hz ?_
  filter_upwards [h,twice_top.eventually (eventually_ge_atTop U.length),
    twice_top.eventually (eventually_gt_atTop 0)] with n hd hn hn'
  exact z.equal_point hn' hn hd he

end Chrono

end Reduction

end Kondo
