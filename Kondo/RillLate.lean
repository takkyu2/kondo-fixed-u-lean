module

public import Kondo.RillRate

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

def CloseSamples (G : (k : ℕ) → Fin k → ℝ) (T : ℝ) (f : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : Fin n, 2 ≤ k.val →
    |G n k - f (stampTime (rowStep T n) k)| ≤ ε

theorem sample_edge (h : CloseSamples G T f) (ht : 0 < T)
    (ha : 0 ≤ a) (hG : ∀ᶠ n in atTop, ∀ k, |G n k| ≤ a)
    (hb : 0 ≤ b) (hF : ∀ t ∈ Set.Icc (0:ℝ) (1/T), |f t| ≤ b) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : Fin n, |G n k - f (stampTime (rowStep T n) k)| ≤
      ε+edgeFee n (a+b) k := by
  filter_upwards [h ε he,hG,eventually_gt_atTop 0] with n hn h0 hd
  intro k
  by_cases hk : 2 ≤ k.val
  · exact (hn k hk).trans (le_add_of_nonneg_right (edgeFee_pos (add_nonneg ha hb) k))
  have hp := step_pos ht hd
  rw [edgeFee,ite_eq_left (show k ∈ curtain n 2 from lt_of_not_ge hk)]
  exact (abs_sub _ _).trans ((add_le_add (h0 k)
    (hF _ ⟨stamp_nn hp k,(stamp_lt hp (step_exact T hd) k).le⟩)).trans
      (le_add_of_nonneg_left he.le))

end Chrono

end Reduction

end Kondo
