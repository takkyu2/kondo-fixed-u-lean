module

public import Kondo.FreshetScale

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

def doublePole (e r s : ℝ) := ((poleDen s e)⁻¹ * (poleDen s r)⁻¹).re

def poleArea (d e r : ℝ) := ∫ s in Set.Ioi d, doublePole e r s

theorem double_cont (e r : ℝ) (hs : 0 < s) : ContinuousAt (doublePole e r) s := by
  have hc (e : ℝ) : ContinuousAt (fun s => (poleDen s e)⁻¹) s :=
    (show Continuous (fun s => poleDen s e) by unfold poleDen;fun_prop).continuousAt.inv₀
      (pole_ne hs e)
  exact Complex.continuous_re.continuousAt.comp ((hc e).mul (hc r))

theorem double_size (e r : ℝ) (hs : 0 < s) : |doublePole e r s| ≤ (s^2)⁻¹ := by
  have hn (e : ℝ) : ‖(poleDen s e)⁻¹‖ ≤ s⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Levels.pole_sq,inv_pow]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,← inv_pow,sq s⁻¹]
  exact mul_le_mul (hn e) (hn r) (norm_nonneg _) (by positivity)

theorem double_int (hd : 0 < d) (e r : ℝ) : IntegrableOn (doublePole e r) (Set.Ioi d) := by
  have hc : ContinuousOn (doublePole e r) (Set.Ioi d) :=
    fun s hs => (double_cont e r (hd.trans hs)).continuousWithinAt
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hd).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp := hd.trans hs
  rw [Real.rpow_neg hp.le,Real.rpow_two,Real.norm_eq_abs]
  exact double_size e r hp

end Chrono

end Reduction

end Kondo
