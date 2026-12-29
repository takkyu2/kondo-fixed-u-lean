module

public import Kondo.TieProduct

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

def both (i : X) (A : Gas.Field X → Gas.Field X → ℝ) :=
  addHalf i false (addHalf i true A)

theorem both_flip (hc : ∀ x y, A y x = -A x y) (i : X) :
    ∀ x y, both i A y x = -both i A x y := contact_flip (contact_flip hc _ _) _ _

theorem expand_avoid (hi : i ∉ Z)
    (hw : (true,i,b) ∉ W ∨ (false,i,b) ∉ W) :
    expand id Z dt g r φ (addHalf i b A) f W = expand id Z dt g r φ A f W := by
  refine (expand_same (a:=0) (D:=A) (U:=W) hi ?_).trans (by rw [zero_mul,sub_zero])
  intro P hp
  rw [zero_mul,sub_zero]
  apply pf_avoid
  simpa only [List.mem_append,off_notMem hp, false_or] using hw

theorem expand_contact (hc : ∀ x y, A y x = -A x y) (hi : i ∉ Z)
    (hu : (true,i,b) ∉ W) (hv : (false,i,b) ∉ W) :
    expand id Z dt g r φ (addHalf i b A) f (countPair i b ++ W) =
      expand id Z dt g r φ A f (countPair i b ++ W) - (1/2)*expand id Z dt g r φ A f W := by
  apply expand_same hi
  intro P hp
  exact pf_contact_prefix hc (by simp)
    (by simp [off_notMem hp,hu]) (by simp [off_notMem hp,hv])

theorem expand_clear (hi : i ∉ Z) (hw : Off i W) :
    expand id Z dt g r φ (both i A) f W = expand id Z dt g r φ A f W := by
  rw [both,expand_avoid hi (Or.inl (off_notMem hw _ _)),
    expand_avoid hi (Or.inl (off_notMem hw _ _))]

end Tied

end Reduction

end Kondo
