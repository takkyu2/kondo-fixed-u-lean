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

theorem Lines.plain {I M : Type} [Fintype I] {W : I → Wire I M} {d : I → I → ℝ} {a : ℝ}
    (h : Lines W d q a) (hd : Travel d) (hq : 0 < q) (i : I) :
    ∑ j, |unmarked W i j| * d i j ≤ a := by
  have hw (k : Link I M) : 0 ≤ wireCost q (d i) k :=
    mul_nonneg (pow_nonneg hq.le _) (add_nonneg zero_le_one (hd.nn _ _))
  have aux (e : List M → Prop) : budgetF (restrictW e W i) (wireCost q (d i)) ≤ a :=
    (budgetF_part _ _ hw).trans (h i)
  have hh : budgetF (plainW W i) (wireCost q (d i)) ≤ a := aux _
  rw [plain_cost] at hh
  refine le_trans (sum_le_sum ?_) hh
  intro j _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simp [wireCost]

theorem Solved.moment (k : Solved dt C U (travelPrice dt s) q δ s V P Q) (i : Place m n) :
    ∑ j, |unmarked (cables P) i j| * meshDist dt i.2.1 j.2.1 ≤ δ*Real.sqrt (Real.sqrt s)/2^32 := by
  have hs := k.level.scale
  have ht : 0 < tariff s := by unfold tariff; positivity
  apply le_of_mul_le_mul_left _ ht
  rw [mul_sum]
  simp_rw [mul_left_comm (tariff s) (|_|)]
  refine (k.spill.plain k.level.hd (mul_pos k.level.account hs) i).trans_eq ?_
  unfold tariff
  ring

end Reduction

end Kondo
