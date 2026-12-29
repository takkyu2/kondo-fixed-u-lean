module

public import Kondo.RillSlice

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

theorem inside_tile (hd : 0 < dt) (he : (n:ℝ)*dt = b) (k : Fin n)
    {x : ℝ} (hx : x ∈ Set.Icc ((k.val:ℝ)*dt) ((k.val:ℝ)*dt+dt)) :
    x ∈ Set.Icc (0:ℝ) b ∧ dist (stampTime dt k) x ≤ dt := by
  have ht : (k.val:ℝ)+1 ≤ n := by exact_mod_cast k.isLt
  have hu := mul_le_mul_of_nonneg_right ht hd.le
  refine ⟨⟨(by positivity : 0 ≤ (k.val:ℝ)*dt).trans hx.1,?_⟩,?_⟩
  · linarith only [hx.2,he,hu]
  rw [Real.dist_eq,stampTime,abs_of_nonpos (sub_nonpos.mpr hx.1)]
  linarith only [hx.2]

end Chrono

end Reduction

end Kondo
