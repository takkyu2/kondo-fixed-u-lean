module

public import Kondo.LadderRule

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable [Fintype I]

theorem tagged_left (A : Matrix I I ℝ) (W : I → Wire I M) :
    taggedW (onLeft A W) = onLeft A (taggedW W) :=
  (restrict_left _ _ _).symm

theorem tagged_right (W : I → Wire I M) (A : Matrix I I ℝ) :
    taggedW (onRight W A) = onRight (taggedW W) A :=
  (restrict_right _ _ _).symm

variable [Fintype M] {U' : Matrix I I ℝ}

theorem Recur.zero (h : Recur W H U' R Z) :
    unmarked Z = unmarked R + unmarked W * U' + unmarked W * H * unmarked Z := by
  cases isEmpty_or_nonempty I with
  | inl h => ext i; exact isEmptyElim i
  | inr hI =>
    have he : brief (M:=M) I [] := ⟨Nat.zero_le _,Fintype.card_pos⟩
    conv_lhs => rw [h,unmarked,restrict_section,ite_eq_left he]
    rw [section_add,section_add,section_right]
    have hu : unmarked (joinedWire W H Z) = unmarked W * H * unmarked Z := by
      rw [joinedWire,section_follow,show unmarked (onLeft H Z) = H*unmarked Z from section_left _ _ _,mul_assoc]
    rw [show sectionAt (joinedWire W H Z) [] = _ from hu]
    rfl

end Reduction

end Kondo
