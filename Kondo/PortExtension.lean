module

public import Kondo.PortPass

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
variable {P K : I → I → ℝ} {D' : D → D → ℝ}

variable [Fintype I]

def mult (P U : I → I → ℝ) (i j : I) := ∑ z, P i z * U z j

/-- Covariance seen by a monomial in the bare variables (left) and
by later external fields (right). Only the cross covariance changes. -/
def extend (F P : I → I → ℝ) (B : L → L → ℝ) (T : I → L) :
    I ⊕ L → I ⊕ L → ℝ
  | .inl i, .inl j => F i j
  | .inr x, .inr y => B x y
  | .inl i, .inr y => ∑ j, P i j * B (T j) y
  | .inr y, .inl i => -(∑ j, P i j * B (T j) y)

def Reproduces (B : L → L → ℝ) (T : I → L) (C : I → I → ℝ) :=
  (∀ x y, B y x = -B x y) ∧ ∀ i j, B (T i) (T j) = C i j

theorem extend_flip (hf : ∀ i j, F j i = -F i j) (hb : ∀ x y, B y x = -B x y)
    (P : I → I → ℝ) (T : I → L) (x y) :
    extend F P B T y x = -extend F P B T x y := by
  cases x <;> cases y <;> simp only [extend,neg_neg]
  · exact hf _ _
  exact hb _ _

theorem lift_split (hf : ∀ i j, F j i = -F i j) (hd : Reproduces D' Z K)
    (he : ∀ i j, F i j = C i j + ∑ k, U i k * ∑ a, U j a * K k a) :
    Split (extend F U D' Z) Sum.inl Sum.inr Z C U := by
  refine ⟨extend_flip hf hd.1 _ _,?_,fun _ _ => rfl⟩
  intro i j
  have hw (k a) : -(D' (Z a) (Z k)) = K k a := by rw [hd.1 (Z k),neg_neg,hd.2]
  simp only [extend,← sum_neg_distrib,← mul_neg,hw]
  rw [he,add_sub_cancel_right]

theorem extend_compose (P : I → I → ℝ) (hd : Split B T A Z C U) (F : I → I → ℝ)
    (x y : I ⊕ D) :
    extend F P B T (x.map id A) (y.map id A) =
      extend F (mult P U) (fun i j => B (A i) (A j)) Z x y := by
  have he (i : I) (y : D) :
      ∑ j, P i j * B (T j) (A y) = ∑ k, mult P U i k * B (A (Z k)) (A y) := by
    simp only [hd.low,mult,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
  cases x <;> cases y <;> simp only [Sum.map_inl,Sum.map_inr,id_eq,extend,he]

end Reduction

end Kondo
