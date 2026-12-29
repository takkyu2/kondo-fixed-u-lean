module

public import Kondo.RetreatPure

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

variable {m n r : ℕ} {dt s t q δ g u T b : ℝ} {E : Levels (oneBody (cubeJ m))}
  {V P Q : GridV m n} {R : GridR m n} {W : GridWeight m n}
  {y : Lab (Cube m)}

theorem Data.return_one (h : Data y E q δ n)
    (p : March E (y.dt n) y.T q δ y.g y.u s V R)
    (he : Continue E (y.dt n) y.T q δ s V P Q)
    (hs : 16 ≤ q*s)
    (ha : Secure y E q (descend s) (mult R (shutter m n (y.dt n) s))) :
    Secure y E q s R := by
  have hp := p.feed.1.1.scale
  have hm := y.mass_pos
  have hu := p.feed.1.1.unit
  have hz := h.empty.trans (mul_le_mul_of_nonneg_left
    (ratio_early h.account hp hu) (by positivity))
  have hh := safe_back (p.seed h.detail (tick_surface _ _) 0 (y.obs n))
    (grid_split h.detail hp (descend s)) he h.account hp hs (by positivity) hz ha
  exact hh.relax h.account hp (by positivity) (mul_nonneg (by norm_num)
    (amp_pos hp).le) (upper_ge hp)

theorem Data.return_all (h : Data y E q δ n)
    (p : March E (y.dt n) y.T q δ y.g y.u s V R) (hs : 16 ≤ q*s) :
    Secure y E q s R := by
  obtain ⟨k,hk⟩ := exists_nat_gt (q*s)
  induction k generalizing s V R with
  | zero => rw [Nat.cast_zero] at hk; linarith
  | succ k ih =>
    by_cases hl : q*s ≤ 2^20
    · exact h.close p hs hl
    obtain ⟨A,B,he,hh⟩ := continue_flow h.detail p.feed
    apply h.return_one p he hs
    have ha : q*descend s = q*s / 2^16 := by unfold descend;ring
    rw [Nat.cast_succ] at hk
    apply ih (advance_march p he hh)
    · rw [ha];linarith
    rw [ha];linarith

end Chrono

end Reduction

end Kondo
