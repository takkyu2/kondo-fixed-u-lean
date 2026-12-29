module

public import Kondo.TerminalLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {s g q : ℝ}

/-- The fourth root pays for an uncontracted pair. A cost of 1/q
per spin also accommodates the external field at the last shell.
Capping that part by s/16 lets us use the bound before stopping. -/
def spinScale (q s : ℝ) := max (s * max (1/2^20) (Real.sqrt (Real.sqrt s)))
  (min (s/16) (1/q))

theorem spinScale_min (hs : 0 < s) : s/2^20 ≤ spinScale q s := by
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (le_max_left ..) hs.le).trans (le_max_left ..)

theorem spinScale_pos (hs : 0 < s) : 0 < spinScale q s :=
  lt_of_lt_of_le (by positivity) (spinScale_min hs)

theorem spinScale_field (hq : 0 < q) (hc : 16 ≤ q*s) : 1/q ≤ spinScale q s := by
  exact le_trans (le_min ((div_le_iff₀ hq).mpr (by linarith only [hc])) le_rfl) (le_max_right ..)

theorem spinScale_le (hs : 0 < s) (hu : s ≤ 1) : spinScale q s ≤ s := by
  refine max_le (mul_le_of_le_one_right hs.le (max_le (by norm_num) ?_))
    (min_le_of_left_le (by linarith only [hs]))
  simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hu)

theorem spinScale_square (hs : 0 < s) : s*amp s ≤ spinScale q s^2 := by
  have hx : s * Real.sqrt (Real.sqrt s) ≤ spinScale q s :=
    (mul_le_mul_of_nonneg_left (le_max_right ..) hs.le).trans (le_max_left ..)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hx 2)
  rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg s),sq,mul_assoc]
  exact le_rfl

theorem spinScale_cap (hs : 0 < s) (h : s ≤ 1/2^16) : spinScale q s ≤ s/16 := by
  refine max_le ?_ (min_le_left ..)
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (max_le (by norm_num) ?_) hs.le
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,h.trans_eq ?_⟩⟩
  norm_num

theorem spinScale_floor (hq : 0 < q) (hc : g*q = 1/2^30)
    (hs : s ≤ 1/2^76) (hb : s ≤ 2^50*g) : spinScale q s ≤ 2^31*g := by
  have he : Real.sqrt (Real.sqrt s) ≤ 1/2^19 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,hs.trans_eq ?_⟩⟩
    norm_num
  have hf : max (1/2^20:ℝ) (Real.sqrt (Real.sqrt s)) ≤ 1/2^19 := max_le (by norm_num) he
  have hg : 0 < g := pos_of_mul_pos_left (show 0 < g*q by rw [hc]; norm_num) hq.le
  refine max_le ?_ (min_le_of_right_le ((div_le_iff₀ hq).mpr (by linarith only [hc])))
  exact (mul_le_mul hb hf (by positivity) (by positivity)).trans_eq (by ring)

end Reduction

end Kondo
