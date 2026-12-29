module

public import Kondo.GaugeDistance
public import Kondo.CubeOrbit
public import Kondo.Color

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

open Conduct

def moveBy (x : Cube m) : GaugeMap (Cube m) :=
  let f := cubeMotion (-x) false (Equiv.refl _)
  ⟨f.site,f.sign,f.sq⟩

theorem move_apply (x y : Cube m) : (moveBy x).perm y = y+x := by
  change y - -x = _
  rw [sub_neg_eq_add]

theorem move_matches (x : Cube m) : (moveBy x).Matches (spatial m) (spatial m) := by
  intro i j
  let f := cubeMotion (-x) false (Equiv.refl _)
  change -cubeJ m (f.site i) (f.site j) = f.sign i * f.sign j * -cubeJ m i j
  rw [f.hop]
  ring

def stride (m : ℕ) (d : Six) : GaugeMap (Cube m) :=
  ⟨Equiv.addRight (delta d + delta d),fun _ => 1,fun _ => one_mul _⟩

theorem stride_apply (x : Cube m) (d : Six) : (stride m d).perm x = straight x d :=
  (add_assoc _ _ _).symm

theorem stride_matches (m : ℕ) (d : Six) : (stride m d).Matches (spatial m) (spatial m) := by
  intro i j
  let z : Cube m := delta d + delta d
  change -cubeJ m (i+z) (j+z) = 1*1* -cubeJ m i j
  have he (a : Six) : step (i+z) a = step i a + z := by unfold step; abel
  have hg (a : Axis) : gauge z a = 1 := (gauge_shift _ _ _).trans (gauge_sq _ _)
  simp [cubeJ,bonds,he,gauge_shift,hg]

def checker (m : ℕ) : GaugeMap (Cube m) :=
  ⟨Equiv.neg _,cubeColor,(cube_bip m).1⟩

theorem neg_hop (i j : Cube m) : cubeJ m (-i) (-j) = cubeJ m i j := by
  rw [cubeJ,bonds,bonds,← Equiv.sum_comp reverseDir]
  refine sum_congr rfl fun d _ => ?_
  have h : delta (m:=m) (reverseDir d) = -delta d := by
    ext k
    cases hd : d.2 <;> by_cases hk : k=d.1 <;> simp [delta,reverseDir,hd,hk]
  rw [step,h,← neg_add,gauge_neg]
  simp only [step,neg_inj]
  by_cases he : i + delta d = j <;> simp [he,reverseDir]

theorem checker_matches (m : ℕ) :
    (checker m).Matches (spatial m) (signBit true • spatial m) := by
  intro i j
  change -cubeJ m (-i) (-j) = cubeColor i * cubeColor j * (signBit true * -cubeJ m i j)
  rw [neg_hop,sign_true]
  by_cases hz : cubeJ m i j = 0
  · simp [hz]
  rw [(cube_bip m).2 i j hz,neg_mul,(cube_bip m).1]
  ring

end GaugeMap

end Reduction

end Kondo
