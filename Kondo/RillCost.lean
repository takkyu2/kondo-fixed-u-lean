module

public import Kondo.RillLeg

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

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}

theorem Slow.stationary (h : Slow z g) (he : Expense z.E z.T) (x y : V) :
    |z.stationary x y| ≤ 1/6 := by
  rw [z.stationary_eq]
  have ht := z.temp
  have hb := strip_product (by positivity : 0 ≤ 1/z.T) (by norm_num : (0:ℝ) ≤ 1/4)
    (continuous_const (y := (1:ℝ))) (fun _ _ => zero_le_one)
    (wave_cont z.E z.T x) (wave_back z.E z.T y)
    (fun i => continuous_const (y := z.staticPair i))
    (fun i _ _ => (h.static_bound i).trans_eq (mul_one _).symm)
  rw [power_back (fun _ => rfl)] at hb
  exact hb.trans (by linarith only [he.1 x,he.1 y])

theorem Slow.replace (h : Slow z g) (he : Expense z.E z.T) (x y : V) :
    |z.induced x y - z.stationary x y| ≤ 8*g := by
  rw [z.delay_eq]
  have hg := h.pos
  have ht := z.temp
  have hc : Continuous (delay z.T) := continuous_id'.min (continuous_const.sub continuous_id')
  have hb := strip_product (by positivity : 0 ≤ 1/z.T) (by positivity : 0 ≤ 4*g)
    hc (fun _ hs => delay_nn hs.1 hs.2)
    (wave_cont z.E z.T x) (wave_back z.E z.T y)
    (fun i => (z.time_cont i).sub (continuous_const (y := z.staticPair i)))
    (fun i _ hs => h.bound hs.1 hs.2 i)
  rw [power_back (show ∀ t, delay z.T (1/z.T-t) = delay z.T t by
    intro t;rw [delay,delay,sub_sub_cancel,min_comm])] at hb
  exact hb.trans (by linarith only [mul_le_mul_of_nonneg_left (he.2 x) hg.le,
    mul_le_mul_of_nonneg_left (he.2 y) hg.le])

end Chrono

end Reduction

end Kondo
