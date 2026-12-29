module

public import Kondo.FluctEstimate
public import Kondo.ThermalJoint
public import Kondo.CubicGreen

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

theorem length_top :
    Tendsto (fun m : ℕ => ((4*m+6:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f:=fun x : ℕ => x)
    (fun x => show x ≤ 4*x+6 by omega) tendsto_id)

theorem volume_top : Tendsto (fun m : ℕ => (Fintype.card (Cube m):ℝ)) atTop atTop := by
  simp only [Cubic.volume_eq]
  exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp length_top

theorem moving_field (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (c : ℕ → Bool) {b : ℕ → ℝ} {h : ℝ}
    (hb : Tendsto b atTop (𝓝 h)) :
    Tendsto (fun m => freeBox g u (θ m) (b m) (c m) m) atTop
      (𝓝 (freeBulk g u T h)) := by
  have hk := hl.prodMk_nhds hb
  have hw : Tendsto (fun m => freeBulk g u (θ m) (b m)) atTop (𝓝 (freeBulk g u T h)) := by
    simpa only [Function.comp_def] using (bulk_continuous hg hu ht h).tendsto.comp hk
  have hr := (((hl.const_mul 4).const_add 24).div_atTop length_top)
  have h₁ := hw.sub hr
  have h₂ := hw.add hr
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hl.eventually (lt_mem_nhds ht)] with m hm
    have hv := (abs_le.mp (Reduction.SectorField.volume hg hu hm (b m) (c m) m)).1
    linarith only [hv]
  filter_upwards [hl.eventually (lt_mem_nhds ht)] with m hm
  have hv := (abs_le.mp (Reduction.SectorField.volume hg hu hm (b m) (c m) m)).2
  linarith only [hv]

theorem moving (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hl : Tendsto θ atTop (𝓝 T)) (c : Bool) (h : ℝ) :
    Tendsto (fun m => freeBox g u (θ m) h c m) atTop (𝓝 (freeBulk g u T h)) :=
  moving_field hg hu ht hl (fun _ => c) tendsto_const_nhds

end Fluct

end Kondo
