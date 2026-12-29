module

public import Kondo.FixedNeel
public import Kondo.FloeLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- Weak-coupling exponents of the two zero-field thresholds. The
liminf and limsup are in box size, at fixed exchange and temperature. -/
theorem cube_fixed_u_neel_limit (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    let b := fun (g T : ℝ) m => gibbs (H (ordering _) (cubeJ m) g u) T false
      (M cubeColor*M cubeColor)/(Fintype.card (Cube m):ℝ)^2
    let L := fun g => sSup {t : ℝ | 0 < t ∧ 0 < liminf (b g t) atTop}
    let R := fun g => sSup {t : ℝ | 0 < t ∧ 0 < limsup (b g t) atTop}
    ∀ θ : ℝ → ℝ, (∀ᶠ g in 𝓝[>] (0:ℝ), θ g ∈ Set.Icc (L g) (R g)) →
      Asymptotics.IsTheta (𝓝[>] (0:ℝ)) θ (fun g => g^2) ∧
      Tendsto θ (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun g => Real.log (θ g) / Real.log g) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  intro b L R θ hs
  have hw : ∀ᶠ g in 𝓝[>] (0:ℝ), θ g ∈ Set.Icc (g^2/160) (2^59*g^2) := by
    filter_upwards [hs,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/2^72 by positivity))] with g h hg hl
    have hd := cube_fixed_u_neel g u hg (le_of_lt hl) hu hu'
    exact ⟨hd.1.trans h.1,h.2.trans (hd.2.2.1.trans hd.2.2.2.1)⟩
  have hz : ∀ᶠ g in 𝓝[>] (0:ℝ), 0 ≤ θ g :=
    hw.mono (fun g h => (show 0 ≤ g^2/160 by positivity).trans h.1)
  refine ⟨⟨?_,?_⟩,?_,Reduction.Chrono.quadratic_exponent (G:=fun x => x)
    (θ:=θ) tendsto_id hw⟩
  · refine Asymptotics.IsBigO.of_bound (2^59) ?_
    filter_upwards [hw,hz] with g h he
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he,abs_of_nonneg (sq_nonneg _)]
    exact h.2
  · refine Asymptotics.IsBigO.of_bound 160 ?_
    filter_upwards [hw,hz] with g h he
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he,abs_of_nonneg (sq_nonneg _)]
    linarith only [h.1]
  have ht : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := (ht.pow 2).const_mul (2^59)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh hz
    (hw.mono (fun _ h => h.2))

end Kondo
