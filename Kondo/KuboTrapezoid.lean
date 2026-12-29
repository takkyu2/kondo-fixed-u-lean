module

public import Kondo.KuboWeights

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {A B X Y : Matrix I I ℝ}

variable {f g j k l : ℝ → ℝ}

theorem upper (hf : ∀ s, HasDerivAt f (g s) s) (hg : ∀ s, HasDerivAt g (j s) s)
    (hc : Continuous j) (hj : ∀ s, 0 ≤ j s) (he : f 0 = f 1) :
    (∫ s in (0:ℝ)..1, f s) ≤ f 1 := by
  let p (s : ℝ) := s*(s-1)/2
  have hp (s : ℝ) : HasDerivAt p (r s) s := by
    have h := hasDerivAt_id' s
    convert! (h.mul (h.sub_const 1)).div_const 2 using 1
    unfold r
    ring
  have h := on_interval (F:=fun s => r s*f s - p s*g s) (f:=f) (k:=fun s => p s*j s)
    (fun s => by
      convert! ((dr s).mul (hf s)).sub ((hp s).mul (hg s)) using 1
      ring)
    (continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt)
    ((continuous_iff_continuousAt.mpr fun s => (hp s).continuousAt).mul hc)
  have hh : (∫ s in (0:ℝ)..1, p s*j s) ≤ 0 := by
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    apply neg_nonneg.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.1 (sub_nonpos.mpr hs.2))
        (by norm_num)) (hj s)
  rw [h,he]
  simp only [show p 0 = 0 by norm_num [p], show p 1 = 0 by norm_num [p],r]
  linarith only [hh]

theorem lower (hf : ∀ s, HasDerivAt f (g s) s) (hg : ∀ s, HasDerivAt g (j s) s)
    (hj : ∀ s, HasDerivAt j (k s) s) (hk : ∀ s, HasDerivAt k (l s) s)
    (hc : Continuous l) (hl : ∀ s, 0 ≤ l s) (he : f 0 = f 1) :
    f 1 - (g 1-g 0)/12 ≤ ∫ s in (0:ℝ)..1, f s := by
  have h := on_interval (F:=fun s => r s*f s-u s*g s+v s*j s-w s*k s)
    (f:=f) (k:=fun s => w s*l s) (fun s => by
      convert! ((((dr s).mul (hf s)).sub ((du s).mul (hg s))).add
        ((dv s).mul (hj s))).sub ((dw s).mul (hk s)) using 1
      ring)
    (continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt)
    ((continuous_iff_continuousAt.mpr fun s => (dw s).continuousAt).mul hc)
  have hh : 0 ≤ ∫ s in (0:ℝ)..1, w s*l s :=
    intervalIntegral.integral_nonneg (by norm_num) (fun s _ => mul_nonneg
      (by unfold w; positivity) (hl s))
  rw [h,he]
  apply le_add_of_le_of_nonneg _ hh
  unfold w v u r
  exact le_of_eq (by ring)

end Kubo

end Kondo
