module

public import Kondo.MomentCostBig
public import Kondo.SquareCurie

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace MomentCost

open Gas Readout Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Z : Op V} {g v u T h s : ℝ} {m : ℕ}

set_option exponentiation.threshold 1024

theorem support (hg : 0 < g) (hl : g < 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) (hs : 0 < s) :
    s * cubeMagnetization g u T ≤ 0.282*g^2 + s^2/(8*T) := by
  by_cases hc : g < 1/2^250 ∨ T < g/40
  · let w : ℝ → ℝ := fun h => s*g/(s-h)
    have hw : Tendsto w (𝓝[>] 0) (𝓝 g) := by
      have hd : ContinuousAt w 0 := by
        unfold w
        exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using hs.ne')
      have hc0 : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) := hd.continuousWithinAt
      simpa only [show w 0 = g by simp [w,hs.ne']] using hc0
    have hy : ∀ᶠ h in 𝓝[>] (0:ℝ), w h ≤ 1/2^250 ∨ T ≤ w h/40 := by
      rcases hc with hc|hc
      · filter_upwards [hw.eventually (gt_mem_nhds hc)] with h hh
        exact Or.inl hh.le
      filter_upwards [(hw.div_const 40).eventually (lt_mem_nhds hc)] with h hh
      exact Or.inr hh.le
    rw [sq g,← mul_assoc]
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (Tiling.derivative hg.le hu ht))
      ((tendsto_const_nhds.mul hw).add tendsto_const_nhds) ?_
    filter_upwards [eventually_mem_nhdsWithin,hw.eventually (gt_mem_nhds hl),hy,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with h hh h1 h2 h3
    exact bulk hg h1.le hu hu' ht h2 hh h3 (mul_div_cancel₀ _ (sub_pos.mpr h3).ne')
  push Not at hc
  have hb : u ≤ g/8 := by linarith only [hc.1,hu']
  have ht' : 2^59*g^2 ≤ T := by
    nlinarith only [hc.2,mul_le_mul_of_nonneg_left hl.le hg.le]
  rw [(cube_curie_bound g u T (Or.inr ⟨hg,hl.le,hu,hb,ht'⟩)).1,mul_zero]
  positivity

theorem envelope (hg : 0 < g) (hl : g < 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) :
    T * cubeMagnetization g u T ^ 2 ≤ 0.141*g^2 := by
  let a := cubeMagnetization g u T
  rcases (Tiling.interval hg.le hu ht).1.eq_or_lt with hz|ha
  · rw [← hz,sq,zero_mul,mul_zero]
    positivity
  have h := support hg hl hu hu' ht (show 0 < 4*T*a by exact mul_pos (by positivity) ha)
  rw [show (4*T*a)^2/(8*T) = 2*T*a^2 by field_simp; ring] at h
  change T*a^2 ≤ _
  change 4*T*a*a ≤ _ at h
  linarith only [h]

end MomentCost

end Kondo
