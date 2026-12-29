module

public import Kondo.FixedUpper
public import Kondo.FjordOrder
public import Kondo.BridgeWindow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- A uniform two-sided bound for the upper endpoint of the ordered
temperatures. The repulsion may be chosen before the exchange coupling.
The threshold in box size may depend on the two couplings. -/
theorem cube_fixed_u_window (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    ∀ g ∈ Set.Ioc (0:ℝ) (1/2^72),
      (∀ᶠ m : ℕ in Filter.atTop, ∀ T : ℝ, 0 < T → T ≤ g^2/160 →
        let ω := gibbs (H (ordering _) (cubeJ m) g u) T false
        0.0004 ≤ ω (M cubeColor * M cubeColor) / (Fintype.card (Cube m):ℝ)^2) ∧
      (∀ T : ℝ, 0 < T → T ≤ g^2/160 → 0.00012 ≤ cubeMagnetization g u T) ∧
      (∀ T : ℝ, 2^59*g^2 ≤ T → cubeMagnetization g u T = 0) ∧
      cubeTc g u ∈ Set.Icc (g^2/160) (2^59*g^2) := by
  intro g hg
  by_cases hs : g ≤ 1/2^250
  · have hm := fun (T : ℝ) (ht : 0 < T) (ht' : T ≤ g^2/160) =>
      fixed_ordered hg.1 hs ⟨hu,hu'⟩ ht ht'
    have hx := (cube_fixed_u_upper u hu (hu'.trans (by norm_num))).1 g ⟨hg.1,hs.trans (by norm_num)⟩
    have ht : 0 < g^2/160 := div_pos (sq_pos_of_pos hg.1) (by norm_num)
    exact ⟨fixed_large hg.1 hs ⟨hu,hu'⟩,hm,hx.1,ordered_boundary ht
      (lt_of_lt_of_le (by norm_num) (hm _ ht le_rfl)) hx.1⟩
  have hb : 8*u ≤ g := by linarith only [hs,hu']
  have hx := (cube_hubbard_window u hu (hu'.trans (by norm_num))).2 g hg hb
  have hc : (2:ℝ)^59*g^2 ≤ 2^59*g^2 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact ⟨Rep.large hg.1 hg.2 hu (by linarith only [hb]),hx.1,
    fun T h => hx.2.1 T (hc.trans h),hx.2.2.1,hx.2.2.2.trans hc⟩

end Kondo
