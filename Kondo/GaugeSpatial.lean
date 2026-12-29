module

public import Kondo.GaugeRadius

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

variable {B : ℝ} {f : Cube m → ℝ}

theorem color_zero (m : ℕ) : cubeColor (0 : Cube m) = 1 := by simp [cubeColor,stagger]

theorem folded (h : ∀ x d, |f x + f (straight x d)| ≤ B) (x y : Cube m) :
    |f (y+x) - cubeColor x * f (y-x)| ≤ (radius x:ℝ)*B := by
  suffices ∀ k : ℕ, ∀ z : Cube m, radius z = k → ∀ w, |f (w+z) - cubeColor z * f (w-z)| ≤ (k:ℝ)*B from
    this _ x rfl y
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hk w
    by_cases hz : z = 0
    · subst z k
      simp [color_zero,radius,lapDist,arc_diag]
    obtain ⟨u,d,rfl,he⟩ := radius_decrease z hz
    have hp := ih (radius u) (by omega) u rfl (step w d)
    have hh : straight (w - step u d) d = step w d - u := by unfold straight step; abel
    have hd := h (w - step u d) d
    rw [hh] at hd
    have ha : w + step u d = step w d + u := by unfold step; abel
    have hx : f (w + step u d) - cubeColor (step u d) * f (w - step u d) =
        (f (step w d + u) - cubeColor u * f (step w d - u)) +
        cubeColor u * (f (w - step u d) + f (step w d - u)) := by
      rw [ha,cube_bipartite]
      ring
    rw [hx,← hk,← he,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,Warp.abs_eq_one ((cube_bip m).1 _),one_mul]
    exact add_le_add hp hd

theorem folded_zero (h : ∀ x d, |f x + f (straight x d)| ≤ B) (x : Cube m) :
    |f x - cubeColor x * f (-x)| ≤ cubeDist 0 x * B := by
  simpa only [zero_add,zero_sub,cubeDist_zero] using folded h x 0

end Reduction

end Kondo
