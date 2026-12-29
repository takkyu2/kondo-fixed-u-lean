module

public import Kondo.ArrivalCost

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

variable [Fintype V]

def markExpense (π : X → V) (Z : VertexPoly X) (q s T : ℝ) (t : V → ℝ) :=
  2^15*spinScale q s^2 + (T*(2^22/q) + ∑ j, arrivals π Z j * t j)

def slotExpense (π : X → V) (O : X → Dir → VertexPoly X) (dt g b q s T : ℝ) (t : V → ℝ)
    (x : X) := dt*b + ∑ a, dt*g*markExpense π (O x a) q s T t

theorem expense_split (π : X → V) (O : X → Dir → VertexPoly X) (dt g b q s T : ℝ)
    (t : V → ℝ) (x : X) :
    slotExpense π O dt g b q s T t x =
      dt*(b+3*g*(2^15*spinScale q s^2) + 3*g*(2^22/q)*T) +
        ∑ j, (∑ a, dt*g*arrivals π (O x a) j)*t j := by
  unfold slotExpense markExpense
  simp only [mul_add,Finset.mul_sum,sum_add_distrib,Finset.sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j : V => fun a : Dir => dt*g*arrivals π (O x a) j*t j)]
  simp only [sum_const,card_univ,Dir,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
  push_cast
  ring

variable [Fintype X]

theorem SpinRates.expense (h : SpinRates π O dt β g b q s)
    (ht : 0 ≤ T) (t : V → ℝ) (i : V) :
    (∑ x ∈ Gas.slots π i, slotExpense π O dt g b q s T t x) ≤
      spinScale q s/32 + T/32 + ∑ j, influence π O dt g i j * t j := by
  simp only [expense_split,sum_add_distrib,← Finset.sum_mul,h.slots]
  rw [sum_comm (s:=Gas.slots π i)]
  refine add_le_add ?_ (le_of_eq ?_)
  swap
  · simp only [influence,Matrix.of_apply,Finset.sum_mul]
  rw [mul_add,← mul_assoc β _ T]
  linarith only [h.one,mul_le_mul_of_nonneg_right h.two ht]

end Reduction

end Kondo
