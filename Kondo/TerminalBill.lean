module

public import Kondo.TerminalPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U R : GridR m n} {V P Q : GridV m n}
  {D : Cube m → Cube m → ℝ}

/-- The last shell only needs a bound on the tagged residual multiplied
by the time length. Keep the price of one mark explicit. -/
structure EndScale (q δ s T : ℝ) : Prop where
  lower : 16 ≤ q*s
  upper : q*s ≤ 2^20
  budget : 2^23*δ*(spinScale q s + 8/q)/q ≤ T

theorem AtScale.bill (h : AtScale V dt q δ s) (hd : TicketMap D)
    (ht : EndScale q δ s T) {L : Key (Place m n) (Marked m n) → ℝ}
    (hl : MarkTests (via locale D) q s L) (i : Place m n) :
    |evalF (leftover V i) L| ≤ 2^12*δ*(spinScale q s + 8/q)/q*amp s := by
  rw [leftover,evalF_add]
  refine (abs_add_le ..).trans ((add_le_add (hl.many_le h.1 (by linarith [ht.lower]) i)
    (hl.one_le (h.2 hd) ht.lower i)).trans ?_)
  have hs := h.1.scale
  have hq := h.1.account
  have hd := h.1.pos
  have ha := amp_pos hs
  have he := spinScale_min (q:=q) hs
  have hu := mul_le_mul_of_nonneg_left ht.upper hs.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he hq.le,
    mul_le_mul_of_nonneg_right hu hq.le,mul_pos hs hq]

def lastMatrix (E : Levels (oneBody (cubeJ m))) (dt T s : ℝ) (V : GridV m n) :=
  let A := Matrix.of (weighted dt (stage E n dt T s))
  dressing A (unmarked (cables V)) * A

theorem AtScale.remainder_le (h : AtScale V dt q δ s) (z : Detailed E n dt T)
    (hd : TicketMap D) (ht : EndScale q δ s T)
    {L : Key (Place m n) (Marked m n) → ℝ}
    (hl : MarkTests (via locale D) q s L) (i : Place m n) :
    |∑ j, lastMatrix E dt T s V i j * evalF (leftover V j) L| ≤ 128*amp s/4 := by
  have hs := h.1.scale
  have ha := amp_pos hs
  have hp := z.temp
  have hu := h.1.pos
  have hq := h.1.account
  have he := spinScale_pos (q:=q) hs
  have hr : ∑ j, |lastMatrix E dt T s V i j| ≤ 2^16*(1/T) :=
    (Mesh.row_le _ i).trans (h.terminal z).row
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right hr
    (show 0 ≤ 2^12*δ*(spinScale q s + 8/q)/q*amp s by positivity)).trans ?_))
  · rw [Finset.sum_mul]
    exact sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h.bill hd ht hl j) (abs_nonneg _)
  have hh := ht.budget
  field_simp at hh
  field_simp
  linarith only [hh]

end Reduction

end Kondo
