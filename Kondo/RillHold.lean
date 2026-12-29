module

public import Kondo.RillLate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open MeasureTheory Kondo.Gas

variable {f : ℝ → ℝ} {G : (k : ℕ) → Fin k → ℝ}
  {a b c ε δ T t dt : ℝ} {n : ℕ} {k : Fin n}

theorem sample_tiles (ht : 0 < T) (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : Fin n, ∀ x ∈ Set.Icc ((k.val:ℝ)*rowStep T n)
      ((k.val:ℝ)*rowStep T n+rowStep T n),
      |f (stampTime (rowStep T n) k) - f x| ≤ ε := by
  obtain ⟨d,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 1/T)).uniformContinuousOn_of_continuous
      hf.continuousOn) ε he
  have hv := (tendsto_nhdsWithin_iff.mp (step_limit ht)).1
  filter_upwards [hv.eventually (gt_mem_nhds hd),eventually_gt_atTop 0] with n hn h0
  intro k x hx
  have hp := step_pos ht h0
  have hhx := inside_tile hp (step_exact T h0) k hx
  rw [← Real.dist_eq]
  exact (hh _ ⟨stamp_nn hp k,(stamp_lt hp (step_exact T h0) k).le⟩ _
    hhx.1 (hhx.2.trans_lt hn)).le

end Chrono

end Reduction

end Kondo
