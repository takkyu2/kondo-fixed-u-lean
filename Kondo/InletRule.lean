module

public import Kondo.FixedUpper
public import Kondo.RipplePin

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

/-- Retain the physical state as well as the rescaled difference.
The price b bounds the field of the difference equation. -/
structure Control (A : Bool → SpinState X) (σ : Spins π) (O : X → Dir → VertexPoly X)
    (ξ : Bool → X → ℝ) (c : Rates X V) (dt β g b q s : ℝ) : Prop where
  rates : SpinRates π O dt β g b q s
  cost : SpinCost π O dt g q s c
  response : SpinResponse π A O dt g b ξ
  bound : Majorant A σ (highPrice s) 1 1
  charged : ChargedBound A σ c (highPrice s) 1 1

omit [Fintype X] [Fintype V] in
theorem vol_single (i : V) : vol {i} = 4 := by simp [vol]

def quiet (q s : ℝ) := 2^15*spinScale q s^2 + 2^22/q
def activeFee (q s : ℝ) := 2^15*spinScale q s^2 + 2*spinScale q s*(2^22/q)

theorem Control.part (H : Control A σ O ξ c dt β g b q s)
    (ha : 0 ≤ a) (ht : ∀ j, 0 ≤ t j) (tr : Travels π σ t P)
    (hf : ∀ z, P {i} (addAt x (some z) f) (axis z) a)
    (hb : ∀ {S f T}, P S f 0 T → |A y f []| ≤ vol S * T)
    (hc : ∀ z, markExpense π (O x z) q s a t ≤ h) :
    |A y (used x f) [] - ξ y x * A true (addAt x none f) []| ≤ dt*3*g*h := by
  have hd := H.rates.step
  have hg := H.rates.coupling
  rw [H.response.occupied,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g:=fun _ => dt*g*h) fun z _ => ?_).trans_eq ?_
  · have hh := H.bound.pair H.rates.scale zero_le_one (W:=[]) (y:=y) (by simp)
      (H.rates.observables x z) ha ht tr (hf z)
      (fun hp => by simpa only [List.length_nil,pow_zero,one_mul] using hb hp)
    simp only [List.length_nil,pow_zero,one_mul,vol_single] at hh
    rw [abs_mul,abs_mul,angle_abs,abs_of_pos hd,abs_of_pos hg]
    refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left (hc z)
      (by norm_num))) (by positivity)).trans_eq (by ring)
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Dir = 3 by rfl]
  push_cast
  ring

end Curie

end Reduction

end Kondo
