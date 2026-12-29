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

theorem shifted (A X Y : Matrix I I ℝ) :
    HasDerivAt (fun h : ℝ => trace (exp (A+h • X)*Y)) (integral A X Y) 0 := by
  have he : integral A X Y = tr Y (∫ s in (0:ℝ)..1, bridge A A X s) :=
    (tr Y).intervalIntegral_comp_comm ((bridge_cont A A X).intervalIntegrable _ _)
  rw [he]
  exact (tr Y).hasFDerivAt.comp_hasDerivAt _ (deriv_exp A X)

theorem tilted (A X Y : Matrix I I ℝ) (T h : ℝ) :
    HasDerivAt (fun r : ℝ => trace (exp ((-1/T) • (A-r • X))*Y))
      (integral ((-1/T) • (A-h • X)) X Y/T) h := by
  let B := (-1/T) • (A-h • X)
  have hd := ((hasDerivAt_id' h).sub_const h).div_const T
  have hx : HasDerivAt (fun r : ℝ => trace (exp (B+r • X)*Y)) (integral B X Y)
      ((h-h)/T) := by
    rw [sub_self,zero_div]
    exact shifted _ _ _
  have hy : (fun r : ℝ => (-1/T) • (A-r • X)) = (fun r => B+((r-h)/T) • X) := by
    funext r
    unfold B
    rw [smul_sub,smul_sub,smul_smul,smul_smul,sub_add,← sub_smul]
    congr 2
    ring
  simp_rw [show ∀ r, (-1/T) • (A-r • X) = B+((r-h)/T) • X from congrFun hy]
  have hh := hx.comp h hd
  simpa only [Function.comp_def,← mul_div_assoc,mul_one,sub_self,zero_div,zero_smul,add_zero] using hh

end Kubo

end Kondo
