module

public import Kondo.RateShell
public import Kondo.RateSource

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

variable {m n : ℕ} {dt T s t r p q e a u g : ℝ} {E : Levels (oneBody (cubeJ m))}

def descend (s : ℝ) := s/2^16
def tariff (s : ℝ) := s^2/2^46
def highPrice (s : ℝ) := 256*amp s
def lowPrice (s : ℝ) := 32*amp s
def allowance (s : ℝ) := 50*s*amp s/2^26

theorem descend_pos (hs : 0 < s) : 0 < descend s := by unfold descend; positivity
theorem descend_le (hs : 0 < s) : descend s ≤ s := by unfold descend; linarith only [hs]
theorem descend_amp (hs : 0 < s) : amp (descend s) = amp s/2^24 := by
  apply (sq_eq_sq₀ (by unfold amp descend; positivity) (by unfold amp; positivity)).mp
  rw [amp_sq (descend_pos hs),div_pow,amp_sq hs,descend]
  ring

theorem amp_pos (hs : 0 < s) : 0 < amp s := by unfold amp; positivity

/-- Scale of the cubic remainder. Dividing by a leg price and by the
travel tariff leaves a summable fourth root of the shell scale. -/
def cubicScale (s : ℝ) := amp s * s^2 * Real.sqrt (Real.sqrt s)

theorem fourth_descend (hs : 0 < s) :
    Real.sqrt (Real.sqrt (descend s)) = Real.sqrt (Real.sqrt s) / 16 := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (descend_pos hs).le,div_pow,Real.sq_sqrt hs.le,descend]
  ring

theorem cubic_descend (hs : 0 < s) :
    cubicScale (descend s) = cubicScale s / 2^60 := by
  rw [cubicScale,descend_amp hs,fourth_descend hs,cubicScale,descend]
  ring

theorem one_rate (hs : 0 < s) (hl : s ≤ 1) :
    (1+tariff s*(912/s))*lowPrice s ≤ (220*amp s)/4 := by
  have he : tariff s * (912/s) = 912*s/2^46 := by unfold tariff; field_simp
  rw [he,lowPrice]
  have ha := amp_pos hs
  linarith only [ha,mul_le_mul_of_nonneg_right hl ha.le]

theorem shell_rate (hs : 0 < s) :
    (676/descend s+tariff s*(2^22/descend s^3)) ≤ (2:ℝ)^26/s := by
  unfold descend tariff
  field_simp
  norm_num

theorem loop_rate (hs : 0 < s) :
    (676/descend s+tariff s*(2^22/descend s^3))*allowance s ≤ 220*amp s/4 := by
  have ha := amp_pos hs
  unfold allowance
  refine (mul_le_mul_of_nonneg_right (shell_rate hs) (by positivity)).trans ?_
  field_simp
  norm_num

variable {V : Place m n → Poly (Place m n) (Marked m n)}

theorem grid_allowed (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) (hq : 0 < q)
    (hv : Localized V (ranges dt (tariff s)) q (highPrice s) (allowance s)) :
    let C := band E n dt T s (descend s)
    Permit C (shutter m n dt s) (joined dt C V) (ranges dt (tariff s))
      (36*amp s) (220*amp s) (lowPrice s) q := by
  have ha := amp_pos hs
  rw [show highPrice s = 36*amp s+220*amp s by unfold highPrice;ring] at hv
  exact grid_permit z hs hl (descend_pos hs) (descend_le hs)
    (by unfold tariff; positivity) (by positivity) (by unfold lowPrice; positivity)
    hq (one_rate hs hl) hv (by unfold allowance; positivity) (loop_rate hs)

theorem uv_allowed (z : Detailed E n dt T) (hq : 0 < q)
    (hv : Localized V (ranges dt (tariff 1)) q (highPrice 1) (allowance 1)) :
    let C := hard E n dt T (descend 1)
    Permit C (identityRow _) (joined dt C V) (ranges dt (tariff 1))
      36 220 (lowPrice 1) q := by
  rw [show highPrice 1 = 36+220 by norm_num [highPrice,amp]] at hv
  refine uv_permit z (descend_pos zero_lt_one) (descend_le zero_lt_one)
    (by norm_num [tariff]) (by norm_num) (by norm_num [lowPrice,amp])
    hq (by norm_num [lowPrice,amp]) hv (by norm_num [allowance,amp]) ?_
  simpa [amp] using loop_rate zero_lt_one

end Reduction

end Kondo
