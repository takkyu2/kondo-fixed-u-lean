module

public import Kondo.TieContact

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {I X : Type} {C D : I → I → ℝ} {x y u v : I} {R : List I}
  {A B : Gas.Field X → Gas.Field X → ℝ} {Z : List X} {i : X} {b c : Bool}
  {W Y : List (Gas.Field X)} {f : Obs X} {φ : X → ℝ} {dt g h r a : ℝ}

theorem half_flip (hc : ∀ x y, A y x = -A x y) (i : X) (b : Bool) :
    ∀ x y, addHalf i b A y x = -addHalf i b A x y := contact_flip hc _ _

theorem expand_count (hc : ∀ x y, A y x = -A x y) (hi : i ∉ Z) (hw : Off i W) (b : Bool) :
    expand id Z dt g r φ (both i A) f (countPair i b ++ W) =
      expand id Z dt g r φ A f (countPair i b ++ W) - 1/2*expand id Z dt g r φ A f W := by
  unfold both
  cases b
  · rw [expand_contact (half_flip hc i true) hi (off_notMem hw _ _) (off_notMem hw _ _),
      expand_avoid hi (Or.inl (by simp [countPair,off_notMem hw])),
      expand_avoid hi (Or.inl (off_notMem hw _ _))]
  rw [expand_avoid hi (Or.inl (by simp [countPair,off_notMem hw])),
    expand_contact hc hi (off_notMem hw _ _) (off_notMem hw _ _)]

theorem expand_leg (hc : ∀ x y, A y x = -A x y) (hi : i ∉ Z) (hw : Off i W) (b c : Bool) :
    expand id Z dt g r φ (both i A) f ((true,i,c)::(false,i,b)::W) =
      expand id Z dt g r φ A f ((true,i,c)::(false,i,b)::W) -
        (if b = c then 1 else 0)* (1/2*expand id Z dt g r φ A f W) := by
  by_cases h : b = c
  · subst c
    rw [ite_eq_left rfl,one_mul]
    exact expand_count hc hi hw b
  rw [ite_eq_right h,zero_mul,sub_zero,both]
  have hh (z : Bool) : (true,i,z) ∉ (true,i,c)::(false,i,b)::W ∨
      (false,i,z) ∉ (true,i,c)::(false,i,b)::W := by
    by_cases he : z = b
    · exact Or.inl (by simp [he,h,off_notMem hw])
    exact Or.inr (by simp [he,off_notMem hw])
  rw [expand_avoid hi (hh false),expand_avoid hi (hh true)]

end Tied

end Reduction

end Kondo
