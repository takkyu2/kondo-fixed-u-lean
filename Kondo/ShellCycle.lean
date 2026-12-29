module

public import Kondo.MeshRotation

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

/-- Shorter distance on a ring, in units of the lattice spacing. -/
def arc (n i j : ℕ) : ℕ := min (i-j+(j-i)) (n-(i-j+(j-i)))

theorem arc_diag (n i : ℕ) : arc n i i = 0 := by simp [arc]
theorem arc_sym (n i j : ℕ) : arc n i j = arc n j i := by unfold arc;omega
theorem arc_tri {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    arc n i k ≤ arc n i j + arc n j k := by
  unfold arc
  omega

theorem arc_turn {n : ℕ} (i : Fin n) : arc n i.val (finRotate n i).val ≤ 1 := by
  rw [next_val]
  unfold arc
  split <;> omega

def lapDist {n : ℕ} (x y : ZMod n) := arc n x.val y.val

variable {n : ℕ} [NeZero n]

theorem lapDist_tri (x y z : ZMod n) : lapDist x z ≤ lapDist x y + lapDist y z :=
  arc_tri (ZMod.val_lt x) (ZMod.val_lt y) (ZMod.val_lt z)

theorem lapDist_step (x : ZMod n) : lapDist x (x+1) ≤ 1 := by
  have hx := ZMod.val_lt x
  rw [lapDist,ZMod.val_add,ZMod.val_one_eq_one_mod]
  rw [Nat.add_mod_mod]
  unfold arc
  rcases (Nat.lt_or_eq_of_le hx) with h|h
  · rw [Nat.mod_eq_of_lt h];omega
  change x.val+1 = n at h
  rw [h,Nat.mod_self];omega

theorem lapDist_back (x : ZMod n) : lapDist x (x-1) ≤ 1 := by
  have h := lapDist_step (x-1)
  rw [sub_add_cancel,lapDist,arc_sym] at h
  exact h

end Mesh

end Kondo
