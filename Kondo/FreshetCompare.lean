module

public import Kondo.FreshetWindow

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

theorem twice_mid (T : ℝ) (hf : Continuous f) (he : ∀ t, f (1/T-t) = f t) :
    (∫ t in (0:ℝ)..1/T, f t) = 2*(∫ t in (0:ℝ)..mid T, f t) := by
  have hh := intervalIntegral.integral_comp_sub_left f (a := (0:ℝ)) (b := mid T) (1/T)
  simp only [he,mid_back,sub_zero] at hh
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (mid T))
    (hf.intervalIntegrable (mid T) (1/T)),← hh,two_mul]

theorem Lab.stationary_mid (z : Lab V) (x : V) :
    z.stationary x x = 2 * paired z.E x z.staticPair z.T := by
  rw [stationary_eq,paired,paired_back z.temp,strip,folded,strip,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  refine twice_mid z.T (((wave_cont z.E z.T x i).mul (wave_back z.E z.T x i)).mul
    continuous_const) ?_
  intro t
  rw [sub_sub_cancel,mul_comm (wave z.E z.T x i (1/z.T-t))]

end Chrono

end Reduction

end Kondo
