module

public import Kondo.GaugeSpace
public import Kondo.GaugeClock
public import Kondo.GaugeReflect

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

theorem spatial_proper (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ)
    (hb : ∀ x y, cubeDist (b.perm x) (b.perm y) = cubeDist x y)
    (hs : b.Matches (spatial m) (spatial m)) :
    ((id (Fin n)).pair b).Proper false E dt T := by
  apply proper_of (p:=id (Fin n)) (b:=b) (r:=false) (dt:=dt) (T:=T) E (fun _ _ => rfl) hb (id_matches _)
  · rw [sign_false,one_smul]
    exact hs
  intro z
  rw [sign_false,one_smul,one_mul]
  exact id_matches _

theorem move_proper (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) (x : Cube m) :
    ((id (Fin n)).pair (moveBy x)).Proper false E dt T := by
  refine spatial_proper E n dt T ?_ (move_matches x)
  intro i j
  rw [move_apply,move_apply,cube_add]

theorem stride_proper (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) (d : Six) :
    ((id (Fin n)).pair (stride m d)).Proper false E dt T :=
  spatial_proper E n dt T (fun i j => cube_add i j (delta d + delta d)) (stride_matches m d)

theorem clock_proper (z : Detailed E n dt T) :
    ((clock n).pair (id (Cube m))).Proper false E dt T := by
  apply proper_of (p:=clock n) (b:=id (Cube m)) (r:=false) (dt:=dt) (T:=T) E (cycle_next _) (fun _ _ => rfl) (clock_lap n dt)
  · rw [sign_false,one_smul]
    exact id_matches _
  intro v
  rw [sign_false,one_smul,one_mul]
  exact clock_line z.temp z.step z.exact_dt v

theorem mirror_proper (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) :
    ((mirror n).pair (checker m)).Proper true E dt T := by
  apply proper_of (p:=mirror n) (b:=checker m) (r:=true) (dt:=dt) (T:=T) E (cycle_rev _) cube_neg (mirror_lap n dt) (checker_matches m)
  intro v i j
  rw [Matrix.smul_apply,smul_eq_mul,sign_true,neg_one_mul,neg_one_mul]
  change halfLine n dt T v i.rev j.rev = 1*1*_
  rw [one_mul,one_mul,half_reflect]

end GaugeMap

end Reduction

end Kondo
