module

public import Kondo.QuayThin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace SectorField

open Tiling OrderingField

variable {m : ℕ} {g u T h s : ℝ} {c : Bool}

variable {b : ℕ → ℝ}

theorem eventual (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : ℕ → Bool)
    (hb : Tendsto b atTop (𝓝 (0:ℝ))) (hp : ∀ᶠ m in atTop, 0 ≤ b m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, response g u T (b m) (c m) m ∈
      Set.Icc 0 (cubeMagnetization g u T + ε) := by
  have hz := limit hg hu ht c (lifted_small hb hp) (lifted_large hp)
  filter_upwards [bracket hg hu ht c hp,hz.eventually (gt_mem_nhds
    (lt_add_of_pos_right (cubeMagnetization g u T) he))] with m hm hs
  exact ⟨hm.1,hm.2.trans hs.le⟩

theorem criterion (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : ℕ → Bool)
    (hb : Tendsto b atTop (𝓝 (0:ℝ))) (hp : ∀ᶠ m in atTop, 0 ≤ b m)
    (h : cubeMagnetization g u T = 0 ∨ Tendsto (fun m => ((4*m+6:ℕ):ℝ)*b m) atTop atTop) :
    Tendsto (fun m => response g u T (b m) (c m) m) atTop (𝓝 (cubeMagnetization g u T)) := by
  rcases h with h|h
  · have hz := limit hg hu ht c (lifted_small hb hp) (lifted_large hp)
    rw [h] at hz ⊢
    have hk := bracket hg hu ht c hp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (hk.mono fun _ he => he.1) (hk.mono fun _ he => he.2)
  refine limit hg hu ht c (tendsto_nhdsWithin_iff.mpr ⟨hb,?_⟩) h
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with m hm
  exact pos_of_mul_pos_right hm (by positivity)

end SectorField

end Reduction

end Kondo
