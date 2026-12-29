module

public import Kondo.RillSpan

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

def strip (b : ℝ) (U : V → ℝ → ℝ) :=
  ∑ i, ∫ t in (0:ℝ)..b, U i t

def power (b : ℝ) (p : ℝ → ℝ) (U : V → ℝ → ℝ) :=
  strip b (fun i t => p t * (U i t)^2)

theorem interval_abs (hb : 0 ≤ b) (hf : Continuous f) (hh : Continuous h)
    (he : ∀ t ∈ Set.Icc (0:ℝ) b, |f t| ≤ h t) :
    |∫ t in (0:ℝ)..b, f t| ≤ ∫ t in (0:ℝ)..b, h t := by
  rw [abs_le]
  constructor
  · rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hb (hh.neg.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
    exact fun t ht => (abs_le.mp (he t ht)).1
  exact intervalIntegral.integral_mono_on hb (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
    (fun t ht => (abs_le.mp (he t ht)).2)

theorem strip_abs (hb : 0 ≤ b) (hu : ∀ i, Continuous (U i)) (hw : ∀ i, Continuous (W i))
    (he : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) b, |U i t| ≤ W i t) :
    |strip b U| ≤ strip b W :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    interval_abs hb (hu i) (hw i) (he i))

end Chrono

end Reduction

end Kondo
