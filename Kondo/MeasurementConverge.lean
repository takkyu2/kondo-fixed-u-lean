module

public import Kondo.MeasurementEstimator

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

open Reduction.SectorField

theorem slopes (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : ℕ → Bool)
    (hb : Tendsto θ atTop (𝓝[>] (0:ℝ)))
    (h : cubeMagnetization g u T = 0 ∨ Tendsto (fun m => ((4*m+6:ℕ):ℝ)*θ m) atTop atTop) :
    Tendsto (fun m => slope g u T (θ m) (c m) m) atTop (𝓝 (cubeMagnetization g u T)) := by
  rcases h with h|h
  · have hp : ∀ᶠ m in atTop, 0 < θ m := hb.eventually self_mem_nhdsWithin
    have h₁ : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (cubeMagnetization g u T)) :=
      h.symm ▸ tendsto_const_nhds
    have h₂ := criterion hg hu ht c (tendsto_nhds_of_tendsto_nhdsWithin hb)
      (hp.mono fun _ h => h.le) (Or.inl h)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
    · filter_upwards [hp] with m hm
      exact div_nonneg (Reduction.SectorField.nonneg hg hu ht _ _ _) hm.le
    exact hp.mono fun m hm => (trap hg hu ht hm (c m) m).1
  exact slope_limit hg hu ht c hb h

theorem converge (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : ℕ → Bool)
    (hb : Tendsto θ atTop (𝓝[>] (0:ℝ)))
    (h : cubeMagnetization g u T = 0 ∨ Tendsto (fun m => ((4*m+6:ℕ):ℝ)*θ m) atTop atTop) :
    Tendsto (fun m => read g u T (θ m) (c m) m) atTop (𝓝 (cubeMagnetization g u T)) := by
  have hx := slopes hg hu ht c hb h
  have h0 := tendsto_nhds_of_tendsto_nhdsWithin hb
  have hy := hx.add ((h0.const_mul g).div_const (4*T^2))
  simp only [mul_zero,zero_div,add_zero] at hy
  have he : ∀ᶠ m in atTop, read g u T (θ m) (c m) m ∈
      Set.Icc (slope g u T (θ m) (c m) m)
        (slope g u T (θ m) (c m) m + g*θ m/(4*T^2)) := by
    filter_upwards [hb.eventually self_mem_nhdsWithin,
      h0.eventually (gt_mem_nhds (by positivity : 0 < 2*T))] with m hm hm'
    exact estimate hg hu ht hm hm'.le _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hy
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end Measurement

end Kondo
