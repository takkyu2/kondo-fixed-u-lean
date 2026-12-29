module

public import Kondo.GaugeMap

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

namespace GaugeMap

theorem lap_add {N : ℕ} [NeZero N] (x y z : ZMod N) :
    lapDist (x+z) (y+z) = lapDist x y := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt z
  have hv (a : ZMod N) :
      (a+z).val = if a.val+z.val < N then a.val+z.val else a.val+z.val-N := by
    rw [ZMod.val_add]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by have := ZMod.val_lt a; omega)]
  rw [lapDist,lapDist,hv,hv]
  unfold Mesh.arc
  split_ifs <;> omega

theorem cube_add (x y z : Cube m) :
    cubeDist (x+z) (y+z) = cubeDist x y :=
  sum_congr rfl fun _ _ => congrArg Nat.cast (lap_add _ _ _)

theorem cube_neg (x y : Cube m) :
    cubeDist (-x) (-y) = cubeDist x y := by
  rw [← cube_add _ _ (x+y),show -x+(x+y)=y by abel,show -y+(x+y)=x by abel,cubeDist_sym]

theorem cycle_next (dt : ℝ) (i j : Fin n) :
    cycleDist dt (finRotate n i) (finRotate n j) = cycleDist dt i j := by
  rw [cycleDist,cycleDist,next_val,next_val]
  congr 2
  unfold Mesh.arc
  split_ifs <;> omega

theorem cycle_rev (dt : ℝ) (i j : Fin n) :
    cycleDist dt i.rev j.rev = cycleDist dt i j := by
  rw [cycleDist,cycleDist,Fin.val_rev,Fin.val_rev]
  congr 2
  unfold Mesh.arc
  omega

end GaugeMap

end Reduction

end Kondo
