module

public import Kondo.BraggChoose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

variable {P δ ε R x y z : ℝ}

theorem Plan.signal_sum (h : Plan g R ε P δ d) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/1024) (hp : 1/(2*a) ≤ P+R) (hz : 0 ≤ z)
    (hx : |x| ≤ δ*z) (hy : |y| ≤ δ*z) : |recover g u a x y| ≤ ε/2*z := by
  have hg := h.spin
  have hd := h.del
  have he := h.tol
  have hh : |a*u/4-1| ≤ 1 := by
    rw [abs_le]
    have hu2 : u ≤ 2 := by linarith only [hb,hg]
    constructor <;> linarith only [mul_nonneg ha.le hu,
      mul_le_mul_of_nonneg_left hu2 ha.le,hl]
  have hi : |y-x+a*u/4*x| ≤ 2*δ*z := by
    rw [show y-x+a*u/4*x = y+(a*u/4-1)*x by ring]
    have hw := mul_le_mul hh hx (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hw
    exact (abs_add_le _ _).trans (by linarith only [hy,hw])
  have hj : 8/(a*g) ≤ 16*(P+R)/g := by
    rw [div_le_div_iff₀ (by positivity) hg]
    linarith only [mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity : 0 < 2*a)).mp hp) hg.le]
  rw [recover,abs_mul,abs_of_pos (by positivity : 0 < 8/(a*g))]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ hg]
  linarith only [mul_le_mul_of_nonneg_right h.signal hz]

theorem Plan.recovered (h : Plan g R ε P δ d) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ht : 0 < T) (hr : T ≤ R)
    (ha : 0 < a) (hl : a ≤ 1/1024) {n : ℕ} (hz : (n+1:ℝ)*(2*a)*T=1)
    (hp : 1/(2*a) ≤ P+R) (hs : d^3 ≤ (s.card:ℝ)) (j : Cube m) :
    |contrast s (fun i => recover g u a (Bragg.signal m g u T a j i) (Bragg.signal m g u T (2*a) j i))| ≤
      ε/2*s.card := by
  rw [recovered_sum]
  have hf : ((↑(2*n+1:ℕ):ℝ)+1)*a*T=1 := by push_cast; linarith only [hz]
  refine h.signal_sum hu hb ha hl hp (by positivity) ?_ ?_
  · exact signal_small h.spin hu hb ht hr ha (by linarith only [hl]) hf hp
      h.scale h.del h.cheap hs j
  exact signal_small h.spin hu hb ht hr (by positivity) (by linarith only [hl]) hz
    ((one_div_le_one_div_of_le (by positivity) (by linarith only [ha])).trans hp)
    h.scale h.del h.cheap hs j

end Bragg

end Kondo
