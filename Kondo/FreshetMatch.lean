module

public import Kondo.FreshetTime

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

theorem exp_cut (he : 0 < e) (b : ℝ) :
    (∫ t in (0:ℝ)..b, Real.exp (-t*e)) = (1 - Real.exp (-b*e))/e := by
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0:ℝ) b) :
      HasDerivAt (fun s => Real.exp (-s*e) / (-e)) (Real.exp (-t*e)) t := by
    convert (((hasDerivAt_id' t).neg.mul_const e).exp.div_const (-e)) using 1
    simp only [Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (fun t => Real.exp (-t*e)) by fun_prop).intervalIntegrable _ _)]
  rw [neg_zero,zero_mul,Real.exp_zero,← sub_div,div_neg,← neg_div,neg_sub]

theorem exp_total (he : 0 < e) :
    Tendsto (fun b => ∫ t in (0:ℝ)..b, Real.exp (-t*e)) atTop (𝓝 (e⁻¹)) := by
  have hh : Tendsto (fun b => Real.exp (-b*e)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const he)
  simp only [exp_cut he]
  simpa only [sub_zero,one_div] using ((tendsto_const_nhds (x := (1:ℝ))).sub hh).div_const e

end Chrono

end Reduction

end Kondo
