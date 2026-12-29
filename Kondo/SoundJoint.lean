module

public import Kondo.SoundLimit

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

def probeField (G : ℕ → ℝ) (m : ℕ) := (G m)^2/((4*m+6:ℕ):ℝ)

theorem probe_small (hg : Tendsto G atTop (𝓝 0)) : Tendsto (probeField G) atTop (𝓝 0) :=
  (hg.pow 2).div_atTop (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (f:=fun x : ℕ => x) (fun x => show x ≤ 4*x+6 by omega) tendsto_id))

theorem Regime.lower (d : Regime G U) (c : ℕ → Bool) :
    ∀ᶠ m in atTop, ∀ t, 0 < t → t ≤ (G m)^2/160 →
      0.00012 ≤ response (G m) (U m) t (probeField G m) (c m) m := by
  filter_upwards [d.large] with m hm
  obtain ⟨hg,hl,hu,hu',hx⟩ := hm
  exact fun _ ht ht' => hx.ordered hg hl hu hu' ht ht' (hx.range hg) (c m)

theorem Regime.upper (d : Regime G U) (c : ℕ → Bool)
    (ht : ∀ᶠ m in atTop, 2^59*(G m)^2 ≤ Θ m) :
    Tendsto (fun m => response (G m) (U m) (Θ m) (probeField G m) (c m) m)
      atTop (𝓝 0) := by
  apply vanishing
  unfold Regime at d
  filter_upwards [d,ht] with m hm hx
  obtain ⟨hg,hl,hu,hu',hb⟩ := hm
  exact ⟨hg,hl,hu,hu',hb,hx⟩

end SectorField

end Reduction

end Kondo
