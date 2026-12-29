module

public import Kondo.FieldEven

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

variable {g u T : ℝ}

theorem right_slope (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    Tendsto (slope (freeBulk g u T) 0) (𝓝[>] 0) (𝓝 (-cubeMagnetization g u T)) := by
  refine (derivative hg hu ht).neg.congr' (Eventually.of_forall ?_)
  intro h
  rw [slope_def_field,sub_zero,← neg_div,neg_sub]

theorem left_slope (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    Tendsto (slope (freeBulk g u T) 0) (𝓝[<] 0) (𝓝 (cubeMagnetization g u T)) := by
  have hn : Tendsto (fun h : ℝ => -h) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,neg_zero] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Iio 0))).neg
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact neg_pos.mpr hh
  refine ((derivative hg hu ht).comp hn).congr' (Eventually.of_forall ?_)
  intro h
  rw [Function.comp_apply,slope_def_field,sub_zero,div_neg,← neg_div,neg_sub,
    ← bulk_even hg hu ht]

theorem two_sided (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) {a : ℝ} :
    HasDerivAt (freeBulk g u T) a 0 ↔ cubeMagnetization g u T = 0 ∧ a = 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  constructor
  · intro h
    have hx := tendsto_nhds_unique (h.mono_left (nhdsLT_le_nhdsNE _)) (left_slope hg hu ht)
    have hy := tendsto_nhds_unique (h.mono_left (nhdsGT_le_nhdsNE _)) (right_slope hg hu ht)
    constructor <;> linarith only [hx,hy]
  rintro ⟨he,rfl⟩
  have hx := left_slope hg hu ht
  have hy := right_slope hg hu ht
  rw [he] at hx
  rw [he,neg_zero] at hy
  rw [← nhdsLT_sup_nhdsGT]
  exact tendsto_sup.mpr ⟨hx,hy⟩

theorem cusp (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    ¬ DifferentiableAt ℝ (freeBulk g u T) 0 ↔ 0 < cubeMagnetization g u T := by
  constructor
  · intro hd
    by_contra! hn
    exact hd (((two_sided hg hu ht).mpr ⟨le_antisymm hn (interval hg hu ht).1,
      rfl⟩).differentiableAt)
  intro hp hd
  exact hp.ne' ((two_sided hg hu ht).mp hd.hasDerivAt).1

end Tiling

end Kondo
