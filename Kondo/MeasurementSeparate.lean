module

public import Kondo.MeasurementHot
public import Kondo.PortMoment

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d v : ℝ} {θ : ℕ → ℝ}

open Reduction.SectorField

theorem separate (hB : Large m g) (hg : 0 < g) :
    let n := (Fintype.card (Cube m):ℝ)
    (n+1)*Real.exp (-(g/10^6)*n) < 0.000001/(n+1) := by
  intro n
  have hn : 0 < n := Cubic.volume m
  have hz : 10^6 < n+1 := by
    unfold n
    rw [Cubic.volume_eq]
    have he := pow_le_pow_left₀ (by norm_num) hB.length 3
    linarith only [he]
  have hh : 3 * Real.log (n+1) < g/10^6*n := by
    unfold n
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_price m) (by norm_num))
    rw [Cubic.volume_eq]
    let L := ((4*m+6:ℕ):ℝ)
    have hc : 100 ≤ L*g := hB.coupling hg
    have hl : 10^6 ≤ L := hB.length
    have hp : 0 < L := lt_of_lt_of_le (by norm_num) hl
    change 3*(4*L) < g/10^6*L^3
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg L),
      mul_le_mul_of_nonneg_right hl hp.le,hp]
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ n+1 by positivity)
  have he := Real.exp_lt_exp.mpr hh
  rw [show (3:ℝ) = (3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)] at he
  rw [neg_mul,Real.exp_neg]
  calc
    _ = (n+1)^3 / Real.exp (g/10^6*n) := by rw [div_eq_mul_inv];ring
    _ < 1 := (div_lt_one (by positivity)).mpr he
    _ < _ := by linarith only [hz]

end Measurement

end Kondo
