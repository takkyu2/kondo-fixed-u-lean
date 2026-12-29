module

public import Kondo.ArrivalSpent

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

variable [Fintype X] {σ : Spins π} {S R B : Finset V} {f F : Obs X} {α p : Gas.Tag}
  {W : List (Gas.Field X)} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop}

variable [Fintype V]

theorem Majorant.pair (h : Majorant A σ (highPrice s) e M) (hs : 0 < s) (hm : 0 ≤ M)
    (hw : (-1:ℝ)^W.length = e) (hz : PairEstimate q s z Z) (hT : 0 ≤ T)
    (ht : ∀ j, 0 ≤ t j) (tr : Travels π σ t P) (hf : P S f (axis z) T)
    (hb : ∀ {S f T}, P S f 0 T → |A y f W| ≤ M*(highPrice s)^W.length * vol S * T) :
    |probePair (A y) Z f W| ≤ M*(highPrice s)^W.length*vol S * markExpense π Z q s T t := by
  have hr : 0 < highPrice s := mul_pos (by norm_num) (amp_pos hs)
  have he : probePair (A y) Z f W = probePair (A y) (spentPair Z) f W +
      probePair (A y) (livePair Z) f W := by rw [probePair,probePair,probePair,← evalF_add,spent_live]
  rw [he,markExpense,mul_add _ (2^15*spinScale q s^2),add_comm (_ * (2^15*spinScale q s^2))]
  exact (abs_add_le _ _).trans (add_le_add (spent_bound hz (by positivity) hT ht tr hf hb)
    (h.live hs hm hw y (tr.good hf) hz))

theorem SpinResponse.used_bound (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (h : Majorant A σ (highPrice s) e M) (hm : 0 ≤ M)
    (hw : (-1:ℝ)^W.length = e) (hT : 0 ≤ T) (ht : ∀ j, 0 ≤ t j) (tr : Travels π σ t P)
    (hf : Gas.Good σ S f) (hx : π x ∈ S) (hp : ∀ z, P S (addAt x (some z) f) (axis z) T)
    (hb : ∀ {S f T}, P S f 0 T → |A y f W| ≤ M*(highPrice s)^W.length * vol S * T) :
    |A y (used x f) W| ≤ M*(highPrice s)^W.length*vol S *
      (|ξ y x| + slotExpense π O dt g 0 q s T t x) := by
  have hr : 0 < highPrice s := mul_pos (by norm_num) (amp_pos k.scale)
  have hv := vol_pos S
  have hd := k.step
  have hg := k.coupling
  rw [H.occupied,slotExpense,mul_zero,zero_add,mul_add,Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
  · rw [abs_mul,mul_comm _ |ξ y x|]
    exact mul_le_mul le_rfl (h true (hf.add_mem hx none) hw) (abs_nonneg _) (by positivity)
  apply sum_le_sum
  intro z _
  rw [abs_mul,abs_mul,angle_abs,abs_of_pos hd,abs_of_pos hg,mul_left_comm _ (dt*g)]
  exact mul_le_mul (by nlinarith : dt*(g/4) ≤ dt*g)
    (h.pair k.scale hm hw (k.observables x z) hT ht tr (hp z) hb) (abs_nonneg _) (by positivity)

end Reduction

end Kondo
