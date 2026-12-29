module

public import Kondo.ArrivalUsed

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

theorem SpinResponse.remove (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (h : Majorant A σ (highPrice s) e M) (hm : 0 ≤ M)
    (hw : (-1:ℝ)^W.length = e) (hT : 0 ≤ T) (ht : ∀ j, 0 ≤ t j) (tr : Travels π σ t P)
    (hf : Gas.Good σ S f) (hi : i ∈ S) (Q : Obs X → Prop)
    (hq : Q (Gas.difference σ i f)) (hv : ∀ x g, Q g → Q (vacant x g))
    (hins : ∀ x, π x = i → ∀ g, Gas.Good σ S g → Q g →
      ∀ z, P S (addAt x (some z) g) (axis z) T)
    (hb : ∀ {S f T}, P S f 0 T → |A y f W| ≤ M*(highPrice s)^W.length * vol S * T)
    (hr : |A y (resetSite σ i f) W| ≤ M*(highPrice s)^W.length * vol (S.erase i) * T)
    (hc : 2 * (∑ x ∈ slots π i, slotExpense π O dt g b q s T t x) ≤ T/4) :
    |A y f W| ≤ M*(highPrice s)^W.length * vol S * T / 2 := by
  let a := M*(highPrice s)^W.length
  have ha : 0 ≤ a := mul_nonneg hm (pow_nonneg (mul_pos (by norm_num) (amp_pos k.scale)).le _)
  have hu := remove_slots hf hi Q hq hv ((LinearMap.proj W).comp (A y))
    (fun x => a * vol S * (|ξ y x| + slotExpense π O dt g 0 q s T t x))
    (fun x hx g hg hq => H.used_bound k h hm hw hT ht tr hg (hx.symm ▸ hi) (hins x hx g hg hq) hb)
  have he : (∑ x ∈ slots π i, (|ξ y x| + slotExpense π O dt g 0 q s T t x)) ≤
      ∑ x ∈ slots π i, slotExpense π O dt g b q s T t x := by
    simp only [slotExpense,mul_zero,zero_add,sum_add_distrib]
    exact add_le_add (H.field y i) le_rfl
  have hc' := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans hc
  refine hu.trans ((add_le_add hr le_rfl).trans ?_)
  rw [← Finset.mul_sum]
  change a * vol (S.erase i) * T + _ ≤ a * vol S * T / 2
  linarith only [mul_le_mul_of_nonneg_left hc' (mul_nonneg ha (vol_pos S).le),
    congrArg (fun z => a*z*T) (vol_erase hi)]

end Reduction

end Kondo
