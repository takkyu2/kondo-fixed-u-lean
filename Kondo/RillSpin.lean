module

public import Kondo.RillRead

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

theorem weighted_young {r q : ℝ} (ha : 0 ≤ a)
    (hp : 0 ≤ b) (hs : |s| ≤ a*b) :
    |r*q*s| ≤ (a/2) * (b*r^2 + b*q^2) := by
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ |r| * |q|)).trans ?_
  have hh : 2*(|r| * |q|) ≤ r^2 + q^2 := by
    nlinarith only [sq_nonneg (|r| - |q|),sq_abs r,sq_abs q]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg ha hp)]

theorem strip_product (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hp : Continuous p) (hn : ∀ t ∈ Set.Icc (0:ℝ) b, 0 ≤ p t)
    (hu : ∀ i, Continuous (U i)) (hw : ∀ i, Continuous (W i))
    (hz : ∀ i, Continuous (Z i))
    (hl : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) b, |Z i t| ≤ a*p t) :
    |strip b (fun i t => U i t * W i t * Z i t)| ≤
      a/2 * (power b p U + power b p W) := by
  have hc (i : V) : Continuous (fun t => p t * U i t^2) := hp.mul ((hu i).pow 2)
  have hd (i : V) : Continuous (fun t => p t * W i t^2) := hp.mul ((hw i).pow 2)
  unfold power
  rw [← strip_add _ hc hd,← strip_scale]
  exact strip_abs hb (fun i => ((hu i).mul (hw i)).mul (hz i))
    (fun i => continuous_const.mul ((hc i).add (hd i)))
    (fun i t ht => weighted_young ha (hn t ht) (hl i t ht))

end Chrono

end Reduction

end Kondo
