module

public import Kondo.KuboHarris

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {A B X Y : Matrix I I ℝ}

variable {f j k : ℝ → ℝ}

def primitive (f j : ℝ → ℝ) (a s : ℝ) := (s-a)*f s - (s-a)^2/2*j s

theorem bound_piece (hf : ∀ s, HasDerivAt f (j s) s) (hj : ∀ s, HasDerivAt j (k s) s)
    (hc : Continuous k) (hk : ∀ s, 0 ≤ k s) (a : ℝ) {x y : ℝ} (h : x ≤ y) :
    primitive f j a y - primitive f j a x ≤ ∫ s in x..y, f s := by
  let r := fun s : ℝ => (s-a)^2/2 * k s
  have hd (s : ℝ) (_ : s ∈ Set.uIcc x y) :
      HasDerivAt (primitive f j a) (f s-r s) s := by
    have hh := (hasDerivAt_id' s).sub_const a
    convert! (hh.mul (hf s)).sub (((hh.pow 2).div_const 2).mul (hj s)) using 1
    unfold r
    simp only [Pi.pow_apply]
    ring
  have h₀ : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hr : Continuous r := by unfold r; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((h₀.sub hr).intervalIntegrable _ _)
  rw [← he,intervalIntegral.integral_sub (h₀.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]
  exact sub_le_self _ (intervalIntegral.integral_nonneg h fun s _ =>
    mul_nonneg (by positivity) (hk s))

/-- Keep a piece at each end of the imaginary-time circle. Their size
can shrink with the temperature, avoiding a divergent error at zero. -/
theorem both (hf : ∀ s, HasDerivAt f (j s) s) (hj : ∀ s, HasDerivAt j (k s) s)
    (hc : Continuous k) (hk : ∀ s, 0 ≤ k s) (he : f 0 = f 1) (hn : ∀ s, 0 ≤ f s)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2)) :
    2*a*f 1 - a^2/2*(j 1-j 0) ≤ ∫ s in (0:ℝ)..1, f s := by
  have h₀ : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hl := bound_piece hf hj hc hk a ha.1
  have hr := bound_piece hf hj hc hk (1-a) (show 1-a ≤ 1 by linarith only [ha.1])
  have hm : 0 ≤ ∫ s in a..1-a, f s := intervalIntegral.integral_nonneg
    (by linarith only [ha.2]) (fun s _ => hn s)
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (h₀.intervalIntegrable (0:ℝ) a) (h₀.intervalIntegrable a (1-a))
  have hj' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (h₀.intervalIntegrable (0:ℝ) (1-a)) (h₀.intervalIntegrable (1-a) 1)
  dsimp only [primitive] at hl hr
  rw [he] at hl
  linarith only [hl,hr,hm,hi,hj']

end Kubo

end Kondo
