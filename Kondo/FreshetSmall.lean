module

public import Kondo.FreshetPower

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

theorem folded_young (hb : 0 ≤ b) (ha : 0 < a)
    (hs : ∀ i, |S i| ≤ 1) (hu : ∀ i, Continuous (U i)) (hw : ∀ i, Continuous (W i)) :
    |folded b S U W| ≤ a * power b (fun _ => 1) U + a⁻¹ * power b (fun _ => 1) W := by
  have hc (i : V) : Continuous (fun t => a * (U i t)^2) := continuous_const.mul ((hu i).pow 2)
  have hd (i : V) : Continuous (fun t => a⁻¹ * (W i t)^2) :=
    continuous_const.mul ((hw i).pow 2)
  simp only [power,one_mul]
  rw [← strip_scale,← strip_scale,← strip_add b hc hd]
  refine strip_abs hb (fun i => ((hu i).mul (hw i)).mul continuous_const)
    (fun i => (hc i).add (hd i)) ?_
  intro i t _
  rw [abs_mul,abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (hs i)).trans ?_
  field_simp
  nlinarith only [sq_nonneg (a*|U i t|-|W i t|),
    mul_nonneg ha.le (mul_nonneg (abs_nonneg (U i t)) (abs_nonneg (W i t))),
    sq_abs (W i t),congrArg (a^2 * ·) (sq_abs (U i t))]

end Chrono

end Reduction

end Kondo
