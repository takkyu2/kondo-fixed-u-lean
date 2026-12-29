module

public import Kondo.SoundLevel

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

theorem Regime.right (d : Regime G U) (hg : Tendsto G atTop (𝓝 0)) :
    Tendsto G atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨hg,d.large.mono fun _ h => h.1⟩

theorem Regime.exponent (d : Regime G U) (hg : Tendsto G atTop (𝓝 0))
    {t : ℕ → ℝ} (ht : ∀ᶠ m in atTop, t m ∈ Set.Icc ((G m)^2/160) (2^59*(G m)^2)) :
    Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun m => Real.log (t m) / Real.log (G m)) atTop (𝓝 2) := by
  refine ⟨?_,Chrono.quadratic_exponent (d.right hg) ht⟩
  have he := (hg.pow 2).const_mul (2^59)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (ht.mono fun _ h => le_trans (by positivity) h.1) (ht.mono fun _ h => h.2)

theorem Regime.endpoint (d : Regime G U) (hg : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun m => cubeTc (G m) (U m)) atTop (𝓝 0) ∧
      Tendsto (fun m => Real.log (cubeTc (G m) (U m)) / Real.log (G m)) atTop (𝓝 2) := by
  apply d.exponent hg
  filter_upwards [d.large] with m hm
  obtain ⟨hp,hl,hu,hu',_⟩ := hm
  exact (cube_fixed_u_window _ hu hu' _ ⟨hp,hl⟩).2.2.2

end SectorField

end Reduction

end Kondo
