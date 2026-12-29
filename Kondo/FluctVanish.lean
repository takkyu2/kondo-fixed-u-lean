module

public import Kondo.FluctUpper

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

variable {m : ℕ} {g u a h : ℝ}
variable {θ : ℕ → ℝ}

theorem upper (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) {e : ℝ} (he : cubeMagnetization g u T ^ 2 < e) :
    ∀ᶠ m in atTop, ∀ c, second g u (θ m) c m < e := by
  have hp := (sq_nonneg _).trans_lt he
  have hx : cubeMagnetization g u T < Real.sqrt e := by
    nlinarith only [Real.sq_sqrt hp.le,Real.sqrt_nonneg e,he]
  simpa only [Real.sq_sqrt hp.le] using uniform hg hu ht hl hx

theorem vanish (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (hz : cubeMagnetization g u T = 0) (c : ℕ → Bool) :
    Tendsto (fun m => second g u (θ m) (c m) m) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun e he => ?_,fun e he => ?_⟩
  · filter_upwards [hl.eventually (lt_mem_nhds ht)] with m hm
    exact he.trans_le (second_nonneg hg hu hm _ _)
  filter_upwards [upper hg hu ht hl (by simpa only [hz,zero_pow (by decide : 2 ≠ 0)] using he :
    cubeMagnetization g u T ^ 2 < e)] with m hm
  exact hm (c m)

end Fluct

end Kondo
