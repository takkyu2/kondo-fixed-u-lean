module

public import Kondo.GaugeConstant
public import Kondo.GaugeActions
public import Kondo.GaugeBlock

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

theorem SymmetricFlow.homogeneous (h : SymmetricFlow E dt T V) (z : Detailed E n dt T) :
    Homogeneous locale (cables V) := by
  intro o a i j q f x
  have ht (k : Fin n) : budgetF (cables V (o,(finRotate n k,x),a)) (markedBill locale q f) =
      budgetF (cables V (o,(k,x),a)) (markedBill locale q f) :=
    marked_shift h (clock_proper z) k x o a q f (fun y => y) (fun _ => rfl)
  rw [constant_clock (f:=fun k => budgetF (cables V (o,(k,x),a)) (markedBill locale q f)) ht i j]
  have hh := marked_shift h (move_proper E n dt T x) j 0 o a q f (fun y => y+x)
    (fun y => move_apply x y.2)
  change budgetF (cables V (o,(j,(moveBy x).perm 0),a)) _ = _ at hh
  rw [move_apply,zero_add] at hh
  exact hh

theorem SymmetricFlow.block (h : SymmetricFlow E dt T V) (he : e.Proper r E dt T)
    (o v a b : Bool) :
    e.Matches (fiberBlock (unmarked (cables V)) o v a b)
      (signBit r • fiberBlock (unmarked (cables V)) o v a b) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,mul_left_comm,← mul_assoc,← mul_assoc]
  exact h.bare he o v a b i j

theorem SymmetricFlow.even (h : SymmetricFlow E dt T V) (he : e.Proper false E dt T)
    (o v a b : Bool) :
    e.Matches (fiberBlock (unmarked (cables V)) o v a b)
      (fiberBlock (unmarked (cables V)) o v a b) := by
  simpa only [sign_false,one_smul] using h.block he o v a b

end Reduction

end Kondo
