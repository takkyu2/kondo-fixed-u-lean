module

public import Kondo.ArrivalState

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

theorem Majorant.extend (h : Majorant A σ r e M) (hr : 0 < r) (hm : 0 ≤ M)
    (hw : (-1:ℝ)^W.length = e) (y : Bool) (hf : Gas.Good σ S f)
    {k : Key (Gas.Field X) (Token X)} (hk : sector 0 k) :
    |A y (attach k.1 f) (k.2++W)| ≤ M*r^W.length*vol S * unitCost 4 r k := by
  have ha : (-1:ℝ)^(k.2++W).length = e := by
    rw [List.length_append,pow_add,even_length hk,one_mul,hw]
  refine (h y (good_attach hf k.1) ha).trans ?_
  refine (mul_le_mul_of_nonneg_left (touched_vol π k.1 S) (by positivity :
    0 ≤ M*r^(k.2++W).length)).trans_eq ?_
  rw [unitCost,List.length_append,pow_add]
  ring

theorem Majorant.live (h : Majorant A σ (highPrice s) e M) (hs : 0 < s) (hm : 0 ≤ M)
    (hw : (-1:ℝ)^W.length = e) (y : Bool) (hf : Gas.Good σ S f)
    (hz : PairEstimate q s z Z) :
    |probePair (A y) (livePair Z) f W| ≤ M*(highPrice s)^W.length*vol S * (2^15*spinScale q s^2) := by
  have hr : 0 < highPrice s := mul_pos (by norm_num) (amp_pos hs)
  have hv := vol_pos S
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz.live (by positivity :
    0 ≤ M*(highPrice s)^W.length*vol S))
  rw [← budgetF_mul]
  exact evalF_abs _ fun k hk => h.extend hr hm hw y hf (live_even hz.even k hk)

theorem Majorant.raise (h : Majorant A σ r e 1) (hr : 0 < r) (hm : 1 ≤ M) :
    Majorant A σ r e M := by
  intro y S f W hf hw
  have hv := vol_pos S
  exact (h y hf hw).trans (by gcongr)

end Reduction

end Kondo
