module

public import Kondo.FixedTransition
public import Kondo.FloeLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 650

/-- Any selection from the positive magnetic frontier has exponent two.
Neither the selection nor the repulsion needs to be continuous. -/
theorem cube_fixed_u_frontier (U θ : ℝ → ℝ)
    (hs : ∀ᶠ g in 𝓝[>] (0:ℝ), 0 ≤ U g ∧ U g ≤ 1/2^253 ∧ 0 < θ g ∧
      θ g ∈ frontier {t : ℝ | 0 < t ∧ 0 < cubeMagnetization g (U g) t}) :
    Asymptotics.IsTheta (𝓝[>] (0:ℝ)) θ (fun g => g^2) ∧
    Filter.Tendsto θ (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Filter.Tendsto (fun g => Real.log (θ g) / Real.log g) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  have hw : ∀ᶠ g in 𝓝[>] (0:ℝ), θ g ∈ Set.Icc (g^2/160) (2^59*g^2) := by
    filter_upwards [hs,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/2^72 by positivity))] with g h hg hl
    exact (cube_fixed_u_transition g (U g) hg (le_of_lt hl) h.1 h.2.1).1 h.2.2
  have hz : ∀ᶠ g in 𝓝[>] (0:ℝ), 0 ≤ θ g := hs.mono (fun _ h => h.2.2.1.le)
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
