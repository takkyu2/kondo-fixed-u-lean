module

public import Kondo.CubeFluctuations
public import Kondo.FixedThermal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- Pointwise order in a local limit forces a field cusp at the limiting
temperature. The low-temperature bound is uniform down to zero exchange. -/
theorem cube_fixed_u_amplitude (g u T : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) :
    (T ≤ g^2/160 → 0.02 ≤ cubeMagnetization g u T) ∧
    ∀ θ : ℕ → ℝ, (∀ m, 0 < θ m) → Tendsto θ atTop (𝓝 T) →
      let ω := fun m => gibbs (H (ordering _) (cubeJ m) g u) (θ m) false
      ∀ (φ : ℕ → ℕ) (W : (Axis → ℤ) → (Axis → ℤ) → ℝ), StrictMono φ →
        (∀ i j, Tendsto (fun n => zz (ω (φ n)) (cubeMod (φ n) i) (cubeMod (φ n) j))
          atTop (𝓝 (W i j))) →
        ∃ b ∈ Set.Icc (0:ℝ) (cubeMagnetization g u T ^ 2),
          ∀ i, Tendsto (fun j => cubeSign i*cubeSign j*W i j) cofinite (𝓝 b) := by
  constructor
  · intro hc
    by_contra! h
    have hx := Fluct.uniform hg.le hu ht (tendsto_const_nhds (x:=T)) h
    obtain ⟨m,hm,hm'⟩ := (hx.and (cube_fixed_u_window u hu hu' g ⟨hg,hl⟩).1).exists
    have hh : 0.0004 ≤ Fluct.second g u T false m := hm' T ht hc
    linarith only [hh,hm false]
  intro θ hθ hp ω φ W hφ hw
  obtain ⟨b,hb,hlim,ho,_⟩ := (cube_fixed_u_thermal g u hg hl hu hu' θ hθ).2 φ W hφ hw
  refine ⟨b,⟨hb.1,?_⟩,ho⟩
  by_contra! he'
  obtain ⟨e,he,hb'⟩ := exists_between he'
  apply hb'.not_ge
  apply le_of_tendsto hlim
  filter_upwards [hφ.tendsto_atTop.eventually (Fluct.upper hg.le hu ht hp he)] with n hn
  exact (hn false).le

end Kondo
