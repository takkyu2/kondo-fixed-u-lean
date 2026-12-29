module

public import Kondo.InletCharge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

open Kondo.Gas

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V}
  {q s g dt T h b η a β : ℝ} {Z : VertexPoly X} {O : X → Dir → VertexPoly X}
  {i j : V} {x : X} {c : Rates X V} {σ : Spins π} {S R B : Finset V}
  {f F : Obs X} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop} {t : V → ℝ}

def loss (β b η g q s : ℝ) := 3*g*activeFee q s + b*(2*(β*shift η g q s))

def slotLoss (dt r β η g q s : ℝ) := dt*(3*g*activeFee q s) + r*(2*(β*shift η g q s))

theorem Control.single (H : Control A σ O ξ c dt β g b q s)
    (hφ : (∑ x ∈ slots π i, |ξ true x|) ≤ β*η)
    (hF : Gas.Good σ ∅ F) (h₀ : F (blank X Mark) = 1)
    (h₁ : A true F [] = 1) (hf : Gas.Good σ {i} f)
    (hp : Charged π {i} (spinTag none) f) (hx : π x = i)
    (he : addAt x none f (blank X Mark) = 1) :
    |A false (used x f) [] - ξ false x| ≤ slotLoss dt |ξ false x| β η g q s := by
  have ht := H.reset hφ hF h₀ h₁ (hf.add_mem (mem_singleton.mpr hx) none)
  rw [he] at ht
  have hh : |ξ false x * (A true (addAt x none f) [] - 1)| ≤
      |ξ false x| * (2*(β*shift η g q s)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have hb := (abs_add_le _ _).trans (add_le_add (H.part_charged hf hp hx) hh)
  rw [mul_sub,mul_one,sub_add_sub_cancel] at hb
  exact hb.trans_eq (by unfold slotLoss;ring)

end Curie

end Reduction

end Kondo
