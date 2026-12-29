module

public import Kondo.LadderAction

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

def paste (m : List M) (k : Link I M) : Link I M := (k.1++m,k.2)

def follow (W Z : I → Wire I M) (i : I) :=
  bindF (W i) fun k => bindF (Z k.2) fun x => Finsupp.single (paste k.1 x) 1

def joinedWire (W : I → Wire I M) (H : Matrix I I ℝ) (Z : I → Wire I M) :=
  follow W (onLeft H Z)

omit [Fintype I] in
theorem follow_eval (W Z : I → Wire I M) (i : I) (l : Link I M → ℝ) :
    evalF (follow W Z i) l =
      evalF (W i) (fun k => evalF (Z k.2) (fun x => l (paste k.1 x))) := by
  simp only [follow,evalF_bind,evalF_single,one_mul]

theorem joinedWire_eval (W : I → Wire I M) (H : Matrix I I ℝ) (Z : I → Wire I M)
    (i : I) (l : Link I M → ℝ) :
    evalF (joinedWire W H Z i) l =
      evalF (W i) (fun k => ∑ j, H k.2 j * evalF (Z j) (fun x => l (paste k.1 x))) := by
  simp only [joinedWire,follow_eval,left_eval]

theorem joinedWire_left (W : I → Wire I M) (H : Matrix I I ℝ) (Z : I → Wire I M)
    (A : Matrix I I ℝ) :
    onLeft A (joinedWire W H Z) = joinedWire (onLeft A W) H Z := by
  funext i
  apply evalF_ext
  intro v
  simp only [left_eval,joinedWire_eval]

theorem joinedWire_right (W : I → Wire I M) (H : Matrix I I ℝ) (Z : I → Wire I M)
    (A : Matrix I I ℝ) :
    onRight (joinedWire W H Z) A = joinedWire W H (onRight Z A) := by
  funext i
  apply evalF_ext
  intro v
  simp only [right_eval,joinedWire_eval,paste]

theorem section_follow (W Z : I → Wire I M) :
    unmarked (follow W Z) = unmarked W * unmarked Z := by
  ext i j
  rw [Matrix.mul_apply]
  change follow W Z i ([],j) = ∑ l, W i ([],l) * unmarked Z l j
  rw [← right_at W (unmarked Z),← evalF_pick,← evalF_pick (onRight W (unmarked Z) i),
    follow_eval,right_eval]
  apply evalF_same
  rintro ⟨m,k⟩ _
  cases m with
  | nil =>
    simp [paste,unmarked,sectionAt]
    exact evalF_pick (Z k) ([],j)
  | cons x m => simp [paste,evalF]

end Reduction

end Kondo
