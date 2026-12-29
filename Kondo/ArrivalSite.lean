module

public import Kondo.ArrivalExpense

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

variable [Fintype V] [Fintype X]

theorem SpinRates.plain (h : SpinRates π O dt β g b q s) (i : V) :
    2 * (∑ x ∈ Gas.slots π i, slotExpense π O dt g b q s 1 0 x) ≤ 1/4 := by
  have he := h.expense zero_le_one 0 i
  simp only [Pi.zero_apply,mul_zero,sum_const_zero,add_zero] at he
  linarith only [he,(spinScale_le (q:=q) h.scale h.unit).trans h.unit]

theorem SpinCost.charged (hc : SpinCost π O dt g q s c) (h : SpinRates π O dt β g b q s)
    (B : Finset V) {R : Finset V} (hi : i ∈ R) :
    2 * (∑ x ∈ Gas.slots π i, slotExpense π O dt g b q s (price c B R) (toll c B) x) ≤
      price c B R/4 := by
  have he := h.expense (hc.stable.price_nonneg B R) (toll c B) i
  linarith only [he,hc.visits B i,hc.stable.toll_le B i,hc.scale,hc.stable.price_mem B hi]

theorem markExpense_nn (h : SpinRates π O dt β g b q s) (Z : VertexPoly X)
    (hT : 0 ≤ T) (ht : ∀ j, 0 ≤ t j) : 0 ≤ markExpense π Z q s T t := by
  have hx := h.account
  exact add_nonneg (by positivity) (add_nonneg (by positivity)
    (sum_nonneg fun _ _ => mul_nonneg (arrivals_nn _ _ _) (ht _)))

end Reduction

end Kondo
