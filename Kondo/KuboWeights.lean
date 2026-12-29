module

public import Kondo.KuboBridge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {A B X Y : Matrix I I ℝ}

def w (s : ℝ) := s^2*(1-s)^2/24

def v (s : ℝ) := s*(1-s)*(1-2*s)/12

def u (s : ℝ) := 1/12 - s*(1-s)/2

def r (s : ℝ) := s-1/2

theorem dw (s : ℝ) : HasDerivAt w (v s) s := by
  convert! (((hasDerivAt_id' s).pow 2).mul (((hasDerivAt_id' s).const_sub 1).pow 2)).div_const 24
    using 1
  unfold v
  simp only [Pi.pow_apply]
  ring

theorem dv (s : ℝ) : HasDerivAt v (u s) s := by
  have h := hasDerivAt_id' s
  convert! (((h.mul (h.const_sub 1)).mul ((h.const_mul 2).const_sub 1))).div_const 12 using 1
  unfold u
  simp only [Pi.mul_apply]
  ring

theorem du (s : ℝ) : HasDerivAt u (r s) s := by
  have h := hasDerivAt_id' s
  convert! ((h.mul (h.const_sub 1)).div_const 2).const_sub (1/12) using 1
  unfold r
  ring

theorem dr (s : ℝ) : HasDerivAt r 1 s := (hasDerivAt_id' s).sub_const _

theorem on_interval {F f k : ℝ → ℝ}
    (h : ∀ s, HasDerivAt F (f s-k s) s) (hf : Continuous f) (hk : Continuous k) :
    (∫ s in (0:ℝ)..1, f s) = F 1 - F 0 + ∫ s in (0:ℝ)..1, k s := by
  apply sub_eq_iff_eq_add.mp
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hk.intervalIntegrable _ _)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((hf.sub hk).intervalIntegrable _ _)

end Kubo

end Kondo
