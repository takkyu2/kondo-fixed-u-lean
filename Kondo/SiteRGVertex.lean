module

public import Kondo.SiteRGEquation

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Gas Kondo.Gas.Hub

variable {X L I M : Type} {dt u g : ℝ} {G : List I → ℝ}
  {C : I → I → ℝ} {B : L → L → ℝ} {φ : X → ℝ} {s : List X}
  {x : X} {a b : Fork I} {T : Gas.Field X → I} {f : Obs X}

abbrev VertexPoly (X : Type) := Poly (Gas.Field X) (Token X)

def direction (o : Bool) : ℝ := if o then 1 else -1

def angle (g : ℝ) (a : Dir) := -(g/4) * cross (axis a) (axis a)

def rotate (o : Bool) (a : Dir) (t : Bool) :=
  sg (axis a) (if o then flip (axis a) t else t)

def cubicWord (o : Bool) (x : X) (t : Bool) : List (Gas.Field X) :=
  [(true,x,!t),(false,x,!t),(!o,x,t)]

def hubbard (u : ℝ) (i : Gas.Field X) : VertexPoly X :=
  Finsupp.single ([],cubicWord i.1 i.2.1 i.2.2) (-(direction i.1 * u))

def coupling (g : ℝ) (i : Gas.Field X) : VertexPoly X :=
  ∑ a : Dir, Finsupp.single ([(i.2.1,a)],[(!i.1,i.2.1,flip (axis a) i.2.2)])
    (direction i.1 * angle g a * rotate i.1 a i.2.2)

def interaction (g u : ℝ) (i : Gas.Field X) : VertexPoly X := coupling g i + hubbard u i

theorem sector_single {m : List (Token X)} {W : List (Gas.Field X)} {n : ℕ}
    (hw : W.length % 2 = n) (r : ℝ) :
    InSector n (Finsupp.single (m,W) r) := by
  apply inSector_of
  intro k hk
  exact Finsupp.single_eq_of_ne (by rintro rfl;exact hk hw)

theorem interaction_odd (g u : ℝ) (i : Gas.Field X) :
    InSector 1 (interaction g u i) :=
  by
    unfold interaction coupling hubbard
    apply InSector.add
    · apply InSector.sum
      intro j _
      apply sector_single
      rfl
    apply sector_single
    norm_num [cubicWord]

@[simp] theorem direction_abs (o : Bool) : |direction o| = 1 := by cases o <;> simp [direction]
@[simp] theorem angle_abs (g : ℝ) (a : Dir) : |angle g a| = |g| /4 := by
  simp [angle,abs_mul,abs_div]
@[simp] theorem rotate_abs (o : Bool) (a : Dir) (t : Bool) : |rotate o a t| = 1 := by simp [rotate]

end Reduction

end Kondo
