module

public import Kondo.FluctPrice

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

theorem eventually_small (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (ha : cubeMagnetization g u T < a) (c : Bool) :
    ∀ᶠ m in atTop, second g u (θ m) c m < a^2 := by
  have ha' := (Tiling.interval hg hu ht).1.trans_lt ha
  have hs₀ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hx⟩ := (hs₀.and ((Tiling.derivative hg hu ht).eventually
    (gt_mem_nhds ha))).exists
  change 0 < h at hh
  change rightSlope g u T h < a at hx
  have hs : Tendsto (fun m => Reduction.SectorField.slope g u (θ m) h c m) atTop
      (𝓝 (rightSlope g u T h)) :=
    ((moving hg hu ht hl c 0).sub (moving hg hu ht hl c h)).div_const h
  have he := ((hl.mul_const (a+1/4)).const_add (g/4)).div_atTop (volume_top.atTop_mul_const hh)
  have hr := (hs.const_sub a).const_mul (2*a^2)
  have hp : 0 < 2*a^2*(a-rightSlope g u T h) := by
    have := sub_pos.mpr hx
    positivity
  filter_upwards [hl.eventually (lt_mem_nhds ht),hs.eventually (gt_mem_nhds hx),
    he.eventually_lt hr hp] with m hm hs' he'
  exact under hg hu hm hh ha' hs' he'

theorem uniform (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (ha : cubeMagnetization g u T < a) :
    ∀ᶠ m in atTop, ∀ c, second g u (θ m) c m < a^2 :=
  eventually_all.mpr (eventually_small hg hu ht hl ha)

end Fluct

end Kondo
