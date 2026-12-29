module

public import Kondo.SoundExponent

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

theorem Regime.levels (d : Regime G U) (hg : Tendsto G atTop (𝓝 0)) (c : ℕ → Bool) :
    ∃ t : ℕ → ℝ, (∀ᶠ m in atTop, crossing G U c m (t m)) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun m => Real.log (t m) / Real.log (G m)) atTop (𝓝 2) := by
  let t (m) := if h : ∃ x, crossing G U c m x then Classical.choose h else 0
  have ht : ∀ᶠ m in atTop, crossing G U c m (t m) := by
    filter_upwards [d.crossed c] with m hm
    rw [show t m = Classical.choose hm by simp [t,hm]]
    exact Classical.choose_spec hm
  exact ⟨t,ht,d.exponent hg (ht.mono fun _ h => ⟨h.1.1.le,h.1.2.le⟩)⟩

end SectorField

end Reduction

end Kondo
