module

public import Kondo.RillHold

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

theorem sample_total (h : CloseSamples G T f) (ht : 0 < T) (hf : Continuous f)
    (ha : 0 ≤ a) (hG : ∀ᶠ n in atTop, ∀ k, |G n k| ≤ a)
    (hb : 0 ≤ b) (hF : ∀ t ∈ Set.Icc (0:ℝ) (1/T), |f t| ≤ b) (he : 0 < ε) :
    ∀ᶠ n in atTop, |rowStep T n * ∑ k, G n k - ∫ t in (0:ℝ)..1/T, f t| ≤
      (1/T)*(2*ε) + rowStep T n*(2*(a+b)) := by
  filter_upwards [sample_edge h ht ha hG hb hF he,sample_tiles ht hf he,
    eventually_gt_atTop 0] with n hn hn' hd
  apply total_cost hf (step_pos ht hd) (step_exact T hd) (add_nonneg ha hb)
  intro k
  apply tile_cost hf (step_pos ht hd)
  intro x hx
  exact (abs_sub_le _ (f (stampTime (rowStep T n) k)) _).trans
    ((add_le_add (hn k) (hn' k x hx)).trans_eq (by ring))

end Chrono

end Reduction

end Kondo
