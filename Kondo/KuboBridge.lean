module

public import Kondo.Comm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {A B X Y : Matrix I I ℝ}

def bridge (A B X : Matrix I I ℝ) (s : ℝ) :=
  exp (s • A) * X * exp ((1-s) • B)

theorem bridge_cont (A B X : Matrix I I ℝ) : Continuous (bridge A B X) := by
  unfold bridge
  fun_prop

theorem flow (A B X : Matrix I I ℝ) (s : ℝ) :
    HasDerivAt (bridge A B X) (bridge A B (A*X-X*B) s) s := by
  have hl := (hasDerivAt_exp_smul_const A s).mul_const X
  have hr := (hasDerivAt_exp_smul_const' B (1-s)).scomp s ((hasDerivAt_id' s).const_sub 1)
  convert! hl.mul hr using 1
  simp only [bridge,Function.comp_apply,Matrix.mul_sub,Matrix.sub_mul,neg_smul,one_smul,
    Matrix.mul_neg,Matrix.mul_assoc]
  rfl

theorem difference (A X : Matrix I I ℝ) (h : ℝ) :
    exp (A+h • X) - exp A = h • ∫ t in (0:ℝ)..1, bridge (A+h • X) A X t := by
  have hd (s : ℝ) (_ : s ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (bridge (A+h • X) A 1) (h • bridge (A+h • X) A X s) s := by
    have hh := flow (A+h • X) A 1 s
    rwa [Matrix.mul_one,Matrix.one_mul,add_sub_cancel_left,bridge,Matrix.mul_smul,Matrix.smul_mul]
      at hh
  have hc := (continuous_const (y:=h)).smul (bridge_cont (A+h • X) A X)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at he
  simpa only [bridge,one_smul,sub_self,zero_smul,exp_zero,mul_one,one_mul,sub_zero] using he.symm

theorem deriv_exp (A X : Matrix I I ℝ) :
    HasDerivAt (fun h : ℝ => exp (A+h • X)) (∫ t in (0:ℝ)..1, bridge A A X t) 0 := by
  have hc : Continuous (Function.uncurry (fun h : ℝ => bridge (A+h • X) A X)) := by
    unfold Function.uncurry bridge
    fun_prop
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hc 0 1
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have he := (hi.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  simp only [zero_smul,add_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [zero_add,zero_smul,add_zero,difference,inv_smul_smul₀ (show h ≠ 0 from hh)]

end Kubo

end Kondo
