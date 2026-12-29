module

public import Kondo.ElimParity
public import Kondo.WickMap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I L M D : Type} {C U F : I → I → ℝ} {B : L → L → ℝ}
  {T : I → L} {A : D → L} {Z : I → D} {dt : ℝ} {i : I}
  {G : List M → List L → ℝ} {V J R : I → Poly I M}

def joined (dt : ℝ) (F : I → I → ℝ) (V : I → Poly I M) [Fintype I] (i : I) :=
  ∑ j, (dt*F i j) • V j

def insertions (G : List M → List L → ℝ) (T : I → L) (m : List M)
    (Y : List L) (k : Key I M) := G (k.1++m) (k.2.map T ++ Y)

/-- The field equation with arbitrary spectator variables. The derivative
of the interaction per unit of imaginary time is V. -/
structure Law [Fintype I] [Fintype M] (dt : ℝ) (B : L → L → ℝ) (T : I → L)
    (V : I → Poly I M) (G : List M → List L → ℝ) : Prop where
  skew : ∀ m, Skew (G m)
  finite : ∀ m Y, G m Y ≠ 0 → m.length ≤ Fintype.card M
  root : ∀ m x Y, remainder B (G m) x Y =
    ∑ i, dt*B x (T i)*evalF (V i) (insertions G T m Y)

/-- The field T i splits into a high field with covariance C and a
linear combination U of the retained variables A (Z j). -/
structure Split [Fintype I] (B : L → L → ℝ) (T : I → L) (A : D → L)
    (Z : I → D) (C U : I → I → ℝ) : Prop where
  flip : ∀ x y, B y x = - B x y
  high : ∀ i j, B (T i) (T j) - ∑ k, U i k * B (A (Z k)) (T j) = C i j
  low : ∀ i y, B (T i) (A y) = ∑ k, U i k * B (A (Z k)) (A y)

def limitState (G : List M → List L → ℝ) (A : D → L) (m : List M) (Y : List D) :=
  G m (Y.map A)

def window (G : List M → List L → ℝ) (T : I → L) (A : D → L) (Z : I → D)
    (m : List M) (Y : List D) : Input I M :=
  fun u X => G (u.1++m) (u.2.map (A ∘ Z) ++ (X.map T ++ Y.map A))

variable [Fintype I]

theorem joined_eval (dt : ℝ) (F : I → I → ℝ) (V : I → Poly I M) (i : I) (w : Key I M → ℝ) :
    evalF (joined dt F V i) w = ∑ j, dt*F i j*evalF (V j) w := by
  simp only [joined,evalF_sum,evalF_scale]

theorem Split.right (h : Split B T A Z C U) (y : D) (i : I) :
    B (A y) (T i) = ∑ k, U i k * B (A y) (A (Z k)) := by
  rw [h.flip (T i),h.low]
  simp only [h.flip (A y),mul_neg,sum_neg_distrib,neg_neg]

end Reduction

end Kondo
