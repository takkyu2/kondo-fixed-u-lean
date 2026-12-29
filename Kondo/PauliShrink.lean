module

public import Kondo.PauliLive

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I M : Type} {a : Dir} {d e : Bool} {x : X} {g u dt s q δ r : ℝ}
  {C U H : I → I → ℝ} {V P Q : I → Poly I M} {A B L : Poly I M} {k : Key I M}
  {F : Warp I M} {l : List (Token X)}

theorem pair_shrink (hq : 0 < q) (hs : 0 < s) (ha : InSector 0 A)
    (hb : budgetF A (unitCost (q*s) (lowPrice s)) ≤ 2^17*s*amp s) :
    budgetF (livePair A) (unitCost (q*descend s) (highPrice (descend s))) ≤
      2^15*descend s*amp (descend s) := by
  have hp : 0 < lowPrice s := mul_pos (by norm_num) (amp_pos hs)
  have hz := (budgetF_part (fun k : Key I M => k.2 ≠ []) A (fun k =>
    (unitCost_pos (mul_pos hq hs) hp k).le)).trans hb
  have ht := mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ (1/2^21)^2)
  rw [← budgetF_mul] at ht
  refine le_trans (le_trans (budgetF_mono _ ?_) ht) ?_
  swap
  · rw [descend_amp hs,descend]
    linarith only [mul_pos hs (amp_pos hs)]
  intro k hk
  have hv : highPrice (descend s) = (1/2^21)*lowPrice s := by
    rw [highPrice,descend_amp hs,lowPrice]; ring
  rw [hv]
  have hx := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2^21)
    (by norm_num) (live_length ha hk)
  unfold unitCost
  rw [mul_pow (1/2^21:ℝ),mul_left_comm ((q*descend s)^k.1.length)]
  exact mul_le_mul hx (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hq (descend_pos hs)).le
    (mul_le_mul_of_nonneg_left (descend_le hs) hq.le) _) (by positivity))
    (by unfold descend;positivity) (by positivity)

end Reduction

end Kondo
