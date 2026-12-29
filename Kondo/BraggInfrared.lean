module

public import Kondo.BraggTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

open Kondo.Flow

theorem signal_bound {n : ℕ} (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ht : 0 < T) (ha : 0 < a) (hl : a ≤ 1/512) (hz : (n+1:ℝ)*a*T = 1)
    (s : Finset (Cube m)) (j : Cube m) :
    (contrast s (signal m g u T a j))^2 ≤ (1/(2*a)+48*a)*cost s*(g/4+T/2) := by
  have hh := cube_thermal_mixed m n g u a T hg hu hb ha hl hz
  have he := applied (legal m g u ht) hh hg.le ha (wave s) j
  rw [wave_energy] at he
  rw [← test]
  exact he

theorem signal_small {n : ℕ} {R ε : ℝ}
    (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1) (ht : 0 < T) (ht' : T ≤ R)
    (ha : 0 < a) (hl : a ≤ 1/512) (hz : (n+1:ℝ)*a*T = 1) {P : ℝ} (hp : 1/(2*a) ≤ P)
    (hd : 0 < d) (he : 0 < ε) (hc : 97*(P+1)*(g/4+R/2) ≤ d*ε^2)
    (hs : d^3 ≤ (s.card:ℝ)) (j : Cube m) :
    |contrast s (signal m g u T a j)| ≤ ε*s.card := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (signal_bound hg hu hb ht ha hl hz s j).trans ?_
  have hx : 1/(2*a)+48*a ≤ P+1 := by linarith only [hp,hl]
  have hp' := (show 0 < 1/(2*a) by positivity).trans_le hp
  have hq := mul_le_mul hx (cost_small hd hs) (cost_nn s) (by positivity)
  apply (mul_le_mul hq (show g/4+T/2 ≤ g/4+R/2 by linarith only [ht'])
    (by positivity) (by positivity)).trans
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (s.card:ℝ))]

end Bragg

end Kondo
