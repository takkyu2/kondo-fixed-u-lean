module

public import Kondo.RillSum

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

theorem sample_limit (h : CloseSamples G T f) (ht : 0 < T) (hf : Continuous f)
    (ha : 0 ≤ a) (hG : ∀ᶠ n in atTop, ∀ k, |G n k| ≤ a) :
    Tendsto (fun n => rowStep T n * ∑ k, G n k) atTop (𝓝 (∫ t in (0:ℝ)..1/T, f t)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1/T)).exists_bound_of_continuousOn
    hf.continuousOn
  have hF : ∀ t ∈ Set.Icc (0:ℝ) (1/T), |f t| ≤ |M| := fun t ht => by
    rw [← Real.norm_eq_abs]; exact (hM t ht).trans (le_abs_self M)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hv := (tendsto_nhdsWithin_iff.mp (step_limit ht)).1
  have hh := hv.mul_const (2*(a+ |M|))
  rw [zero_mul] at hh
  filter_upwards [sample_total h ht hf ha hG (abs_nonneg _) hF
    (by positivity : 0 < ε*T/4),hh.eventually (gt_mem_nhds (half_pos he))] with n hn hc
  rw [Real.dist_eq]
  refine hn.trans_lt ?_
  rw [show 1/T*(2*(ε*T/4)) = ε/2 by field_simp;ring]
  exact (add_lt_add_right (show rowStep T n * (2*(a+ |M|)) < ε/2 from hc) _).trans_eq
    (add_halves ε)

end Chrono

end Reduction

end Kondo
