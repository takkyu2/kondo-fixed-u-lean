module

public import Kondo.ArrivalCount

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

variable [Fintype X] [Fintype V]

structure SpinRates (π : X → V) (O : X → Dir → VertexPoly X) (dt β g h q s : ℝ) : Prop where
  step : 0 < dt
  coupling : 0 < g
  account : 0 < q
  scale : 0 < s
  unit : s ≤ 1
  field : 0 ≤ h
  slots : ∀ i, ∑ _x ∈ Gas.slots π i, dt = β
  one : β*(h+3*g*(2^15*spinScale q s^2)) ≤ spinScale q s/32
  two : β*(3*g*(2^22/q)) ≤ 1/32
  observables : ∀ x a, PairEstimate q s a (O x a)

def influence (π : X → V) (O : X → Dir → VertexPoly X) (dt g : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => ∑ x ∈ slots π i, ∑ a, dt*g*arrivals π (O x a) j

omit [Fintype V] in
theorem SpinRates.nn (h : SpinRates π O dt β g b q s) (i j : V) :
    0 ≤ influence π O dt g i j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_pos h.step h.coupling).le
    (arrivals_nn _ _ _)

theorem SpinRates.row (h : SpinRates π O dt β g b q s) (i : V) :
    ∑ j, influence π O dt g i j ≤ 1/32 := by
  simp only [influence,Matrix.of_apply]
  rw [sum_comm]
  refine le_trans ?_ h.two
  rw [← h.slots i,Finset.sum_mul]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  have h₁ : (∑ _ : Dir, dt*g*(2^22/q)) = dt*(3*g*(2^22/q)) := by
    simp [Dir]; ring
  rw [← h₁]
  apply sum_le_sum
  intro a _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (arrivals_sum π (h.observables x a)) (mul_pos h.step h.coupling).le

end Reduction

end Kondo
