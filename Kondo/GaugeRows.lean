module

public import Kondo.GaugeComm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}
open GaugeMap Conduct
variable {R : Matrix (MeshBox m n) (MeshBox m n) ℝ}

theorem SymmetricFlow.smooth_rows (h : SymmetricFlow E dt T V)
    (z : Detailed E n dt T) (hl : 0 < l) (o a : Bool) (i j : Fin n) (x : Cube m) :
    let A := unmarked (cables V) * panes m n dt l
    (∑ k, |A (o,(i,x),a) k|) = ∑ k, |A (o,(j,0),a) k| := by
  let A := unmarked (cables V) * panes m n dt l
  let f := fun k : Fin n => ∑ z, |A (o,(k,x),a) z|
  have ht (k : Fin n) : f (finRotate n k) = f k :=
    h.smooth (clock_proper z) hl o a (k,x)
  refine (constant_clock ht i j).trans ?_
  have he := h.smooth (move_proper E n dt T x) hl o a (j,0)
  change (∑ k, |A (o,(j,(moveBy x).perm 0),a) k|) = _ at he
  rw [move_apply,zero_add] at he
  exact he

theorem row_by_vec {I : Type} [Fintype I] {A : Matrix I I ℝ} {i : I} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ f, |(A *ᵥ f) i| ≤ c*‖f‖) : ∑ j, |A i j| ≤ c := by
  let f := fun j => if 0 ≤ A i j then (1:ℝ) else -1
  have hf : ‖f‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    unfold f
    split <;> simp
  refine le_trans ?_ ((h f).trans ((mul_le_mul_of_nonneg_left hf hc).trans_eq (mul_one _)))
  apply le_trans _ (le_abs_self _)
  apply le_of_eq
  unfold Matrix.mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  unfold f
  split
  next ht => rw [abs_of_nonneg ht,mul_one]
  next ht => rw [abs_of_neg (lt_of_not_ge ht),mul_neg_one]

end Reduction

end Kondo
