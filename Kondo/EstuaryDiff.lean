module

public import Kondo.EstuaryReal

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

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

open DOS
variable {η : V → ℝ}

theorem double_sub (hs : 0 < s) (e r : ℝ) :
    (e-r) * doublePole e r s = poleReal e s - poleReal r s := by
  have hh : ((e:ℂ)-r) * ((poleDen s e)⁻¹ * (poleDen s r)⁻¹) =
      (poleDen s e)⁻¹ - (poleDen s r)⁻¹ := by
    have he := pole_ne hs e
    have hr := pole_ne hs r
    field_simp
    unfold poleDen
    ring
  rw [← Complex.ofReal_sub] at hh
  simpa only [poleReal,doublePole,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.sub_re] using congrArg Complex.re hh

theorem area_sub (hd : 0 < d) (e r : ℝ) :
    (e-r) * poleArea d e r = -Real.arctan (e/d) - -Real.arctan (r/d) := by
  rw [poleArea,← integral_const_mul,← pole_integral e hd,← pole_integral r hd,
    ← integral_sub (pole_integrable _ hd) (pole_integrable _ hd)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hs => double_sub (hd.trans hs) _ _)

end Chrono

end Reduction

end Kondo
