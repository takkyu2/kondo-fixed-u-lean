module

public import Kondo.TieUpper
public import Kondo.HotTc

@[expose] public section

noncomputable section

open Classical Filter Topology

namespace Kondo

theorem Reduction.FixedRange.tc {g u : ℝ} (h : Reduction.FixedRange g u) :
    cubeTc g u ∈ Set.Icc 0 (2^59*g^2) := by
  let S := {T : ℝ | 0 < T ∧ 0 < cubeMagnetization g u T}
  have hu : 2^59*g^2 ∈ upperBounds S := by
    intro T ht
    exact le_of_not_gt fun hb => ht.2.ne' (Reduction.Tied.upper h hb.le)
  change sSup S ∈ _
  rcases S.eq_empty_or_nonempty with he|⟨T,hT⟩
  · rw [he,Real.sSup_empty]
    exact ⟨le_rfl,by positivity⟩
  exact ⟨hT.1.le.trans (le_csSup ⟨_,hu⟩ hT),csSup_le ⟨_,hT⟩ hu⟩

/-- The upper bound holds on a rectangle in the two couplings.
The order of the field and volume limits is built into cubeMagnetization. -/
theorem cube_fixed_u_upper (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2^131) :
    (∀ g ∈ Set.Ioc (0:ℝ) (1/2^72), (∀ T : ℝ, 2^59*g^2 ≤ T → cubeMagnetization g u T = 0) ∧
      cubeTc g u ∈ Set.Icc 0 (2^59*g^2)) ∧
    Filter.Tendsto (fun g => cubeTc g u) (𝓝[>] 0) (𝓝 0) := by
  have hr (g : ℝ) (hg : g ∈ Set.Ioc (0:ℝ) (1/2^72)) : Reduction.FixedRange g u :=
    ⟨hg.1,hg.2,hu,hu'⟩
  refine ⟨fun g hg => ⟨fun _ => Reduction.Tied.upper (hr g hg),(hr g hg).tc⟩,?_⟩
  have he : ∀ᶠ g in 𝓝[>] (0:ℝ), cubeTc g u ∈ Set.Icc 0 (2^59*g^2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/2^72 by positivity))] with g hg ht
    exact (hr _ ⟨hg,le_of_lt ht⟩).tc
  have hh : Tendsto (fun g : ℝ => 2^59*g^2) (𝓝[>] 0) (𝓝 0) := by
    have hl : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hl.pow 2).const_mul (2^59)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end Kondo
