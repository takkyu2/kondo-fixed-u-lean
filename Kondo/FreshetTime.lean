module

public import Kondo.FreshetCompare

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


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

theorem Slow.static_limit (h : Slow z g) (he : InverseRow z.E) (hl : z.T ≤ 1/2^180)
    (x : V) {r : ℝ} (hr : Tendsto (frozen z.E x z.staticPair) atTop (𝓝 r)) :
    |z.stationary x x - 2*r| ≤ 1/2^76 := by
  have ht := ((tendsto_const_nhds (x := z.stationary x x)).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul hr)).abs
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop (mid z.T)] with b hb
  change |z.stationary x x - 2*frozen z.E x z.staticPair b| ≤ _
  rw [z.stationary_mid,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hm := he.frozen_large z.temp hl (fun i => (h.static_bound i).trans (by norm_num)) x hb
  linarith only [hm]

end Chrono

end Reduction

end Kondo
