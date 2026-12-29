module

public import Kondo.SoundJoint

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

set_option exponentiation.threshold 650

variable {G U Θ b : ℕ → ℝ}

def crossing (G U : ℕ → ℝ) (c : ℕ → Bool) (m : ℕ) (t : ℝ) : Prop :=
  let R := fun x => response (G m) (U m) x (probeField G m) (c m) m
  t ∈ Set.Ioo ((G m)^2/160) (2^59*(G m)^2) ∧ R t = 0.0001 ∧
    ∀ x, t < x → R x < 0.0001

theorem Regime.crossed (d : Regime G U) (c : ℕ → Bool) :
    ∀ᶠ m in atTop, ∃ t, crossing G U c m t := by
  filter_upwards [d.large] with m hm
  obtain ⟨hg,hl,hu,hu',hx⟩ := hm
  exact hx.crossing hg hl hu hu' (hx.range hg) le_rfl (c m)
    ⟨hx.separate,by norm_num⟩

theorem Regime.zero_field (d : Regime G U) (hg : Tendsto G atTop (𝓝 0))
    (c : ℕ → Bool) (ht : ∀ᶠ m in atTop, 2^59*(G m)^2 ≤ Θ m)
    (o : ∀ m, Cube m → ℕ) (ho : ∀ m, Function.Injective (o m))
    (f : ∀ m, Cube m → ℝ) (hf : ∀ m i, |f m i| ≤ 1) :
    Tendsto (fun m => gibbs (H (o m) (cubeJ m) (G m) (U m)) (Θ m) (c m)
      (M (f m)*M (f m)) / (Fintype.card (Cube m):ℝ)^2) atTop (𝓝 0) := by
  refine variance_limit ?_ o ho c f hf d.log_limit
  filter_upwards [d.large,ht,hg.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2^128 by positivity))] with m hm hx hl
  exact ⟨hm.1,hl.le,hm.2.2.1,hm.2.2.2.1.trans (by norm_num),hx⟩

end SectorField

end Reduction

end Kondo
