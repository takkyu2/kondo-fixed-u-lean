module

public import Kondo.RillPair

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

theorem strip_add (b : ℝ) (hu : ∀ i, Continuous (U i)) (hw : ∀ i, Continuous (W i)) :
    strip b (fun i t => U i t + W i t) = strip b U + strip b W := by
  rw [strip,strip,strip,← sum_add_distrib]
  exact sum_congr rfl fun i _ => intervalIntegral.integral_add
    ((hu i).intervalIntegrable _ _) ((hw i).intervalIntegrable _ _)

theorem strip_sub (b : ℝ) (hu : ∀ i, Continuous (U i)) (hw : ∀ i, Continuous (W i)) :
    strip b (fun i t => U i t - W i t) = strip b U - strip b W := by
  rw [strip,strip,strip,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => intervalIntegral.integral_sub
    ((hu i).intervalIntegrable _ _) ((hw i).intervalIntegrable _ _)

theorem strip_scale (b a : ℝ) (U : V → ℝ → ℝ) :
    strip b (fun i t => a * U i t) = a * strip b U := by
  simp only [strip,Finset.mul_sum,intervalIntegral.integral_const_mul]

def back (b : ℝ) (U : V → ℝ → ℝ) (i : V) (t : ℝ) := U i (b-t)

theorem power_back (hs : ∀ t, p (b-t) = p t) (U : V → ℝ → ℝ) :
    power b p (back b U) = power b p U := by
  unfold power strip
  refine sum_congr rfl fun i _ => ?_
  have he := intervalIntegral.integral_comp_sub_left (fun t => p t * U i t ^ 2)
    (a := (0:ℝ)) (b := b) b
  simpa only [sub_self,sub_zero,hs,back] using he

end Chrono

end Reduction

end Kondo
