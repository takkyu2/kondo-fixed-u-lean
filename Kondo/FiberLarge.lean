module

public import Kondo.FiberMap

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {n m r k : ℕ}
  {s t b a dt T q δ g u : ℝ} {R D A : StrandMat V n}
  {W : List (Strand V n)} {l : Pick V n} (z : Lab V)

theorem Lab.long_bound (hz : z.ready t r n)
    (h : Focus (z.F n) R D A s) (hr : r ≤ W.length + l.length) :
    |spread (z.value l) (W.map A)| ≤ 2*z.mass * 2^l.length * (4096*amp s)^W.length := by
  have hp := amp_pos h.small
  have hm := z.mass_pos
  refine (z.large hz.1 hz.2.1 h l W).trans (le_trans
    (mul_le_mul_of_nonneg_right (hz.2.2.2.1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hr) hm.le)) (by positivity)) ?_)
  rw [pow_add,show (4096:ℝ)*amp s = 2*(2048*amp s) by ring,mul_pow (2:ℝ)]
  have he := pow_le_pow_left₀ (show 0 ≤ 22*amp s by positivity)
    (show 22*amp s ≤ 2048*amp s by linarith) W.length
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ z.mass * 2^W.length * 2^l.length by positivity),
    show 0 ≤ z.mass * 2^W.length * 2^l.length * (2048*amp s)^W.length by positivity]

end Chrono

end Reduction

end Kondo
