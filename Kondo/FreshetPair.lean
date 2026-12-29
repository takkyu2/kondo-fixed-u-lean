module

public import Kondo.FreshetYoung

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

theorem folded_change (b : ℝ) (S : V → ℝ) (U W : V → ℝ → ℝ) :
    folded b S U W = ∑ i, (∫ t in (0:ℝ)..b, U i t * W i t) * S i := by
  simp only [folded,strip,intervalIntegral.integral_mul_const]

theorem tail_abs (ha : 0 ≤ a) (hb : a ≤ b) (hf : Continuous f) (hh : Continuous h)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) b, 0 ≤ h t)
    (he : ∀ t ∈ Set.Icc a b, |f t| ≤ h t) :
    |(∫ t in (0:ℝ)..b, f t) - (∫ t in (0:ℝ)..a, f t)| ≤ ∫ t in (0:ℝ)..b, h t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
    (hf.intervalIntegrable a b),add_sub_cancel_left]
  refine le_trans (b := ∫ t in a..b, h t) ?_ ?_
  · rw [abs_le]
    constructor
    · rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on hb (hh.neg.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _) (fun t ht => (abs_le.mp (he t ht)).1)
    exact intervalIntegral.integral_mono_on hb (hf.intervalIntegrable _ _)
      (hh.intervalIntegrable _ _) (fun t ht => (abs_le.mp (he t ht)).2)
  refine intervalIntegral.integral_mono_interval ha hb le_rfl ?_ (hh.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hn t ⟨ht.1.le,ht.2⟩

end Chrono

end Reduction

end Kondo
