module

public import Kondo.MomentCostLevel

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

theorem contained (hg : 0 < g) (hl : g < 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) {a : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 0.02) :
    top g u a ≤ cubeTc g u := by
  have ht := (attained hg hl hu hu' ha).1
  exact le_of_not_gt fun hh => (ha.1.trans_le ht.2).ne'
    ((cube_fixed_u_transition g u hg hl.le hu hu').2.2.2.2.2.1 _ hh)

theorem recovery (hg : 0 < g) (hl : g < 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    Tendsto (top g u) (𝓝[>] 0) (𝓝 (cubeTc g u)) := by
  have hn : {t : ℝ | 0 < t ∧ 0 < cubeMagnetization g u t}.Nonempty := by
    have hh := base hg hl hu hu' (le_refl (0.02:ℝ))
    exact ⟨_,hh.1,lt_of_lt_of_le (by norm_num) hh.2⟩
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Set.Ioc (0:ℝ) 0.02 := by
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 0.02))] with a ha ha'
    exact ⟨ha,ha'.le⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨t,ht,ht'⟩ := exists_lt_of_lt_csSup hn hb
    filter_upwards [he,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with a ha hx
    exact ht'.trans_le ((attained hg hl hu hu' ha).2 ⟨ht.1,hx.le⟩)
  intro b hb
  filter_upwards [he] with a ha
  exact (contained hg hl hu hu' ha).trans_lt hb

end MomentCost

end Kondo
