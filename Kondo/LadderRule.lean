module

public import Kondo.LadderOrder
public import Kondo.LadderProject

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable [Fintype I]

variable [Fintype M]

def brief (I : Type) [Fintype I] (m : List M) :=
  m.length ≤ Fintype.card M ∧ 1 ≤ Fintype.card I

theorem cables_clip (Q : I → Poly I M) :
    cables (fun i => clip (Q i)) = restrictW (brief I) (cables Q) := by
  funext i
  ext k
  rcases k with ⟨m,j⟩
  rw [cables,wires_at,clip,Finsupp.filter_apply,restrict_at]
  change (if _ then Q i (m,[j]) else 0) = if _ then Q i (m,[j]) else 0
  rfl

def Recur (W : I → Wire I M) (H U : Matrix I I ℝ) (R Z : I → Wire I M) :=
  Z = restrictW (brief I) (R + onRight W U + joinedWire W H Z)

theorem Loaded.recur (h : Loaded W dt C U P Q) :
    Recur W (Matrix.of (weighted dt C)) (Matrix.of U) (cables P) (cables Q) := by
  let H := Matrix.of (weighted dt C)
  let B := Matrix.of U
  have hx : Q = fun i => clip (((P + wind W B letter) + wind W H Q) i) :=
    funext h
  unfold Recur
  change cables Q = restrictW (brief I) (cables P + onRight W B + joinedWire W H (cables Q))
  rw [← cables_letter,← cables_wind,← cables_add,← cables_add,← cables_clip]
  exact congrArg cables hx

theorem Recur.right {U : Matrix I I ℝ} (h : Recur W H U R Z) (A : Matrix I I ℝ) :
    onRight Z A = restrictW (brief I)
      (onRight R A + onRight W (U*A) + joinedWire W H (onRight Z A)) := by
  conv_lhs => rw [h]
  rw [restrict_right,right_plus,right_plus,rr,joinedWire_right]

theorem Recur.both {U : Matrix I I ℝ} (h : Recur W H U R Z) (A : Matrix I I ℝ)
    (hc : U*A = A*U) :
    Reduction.both A Z = restrictW (brief I)
      (Reduction.both A R + onRight (Reduction.both A W) U +
       joinedWire (onLeft A W) H (onRight Z A)) := by
  conv_lhs =>
    rw [Reduction.both,h.right,restrict_left,left_plus,left_plus,hc,← rr,lr A (onRight W A),
      joinedWire_left]
  rfl

end Reduction

end Kondo
