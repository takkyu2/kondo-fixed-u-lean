module

public import Kondo.LadderMix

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

def fees (w : List M → ℝ) (k : Link I M) := w k.1

def Mass (W : I → Wire I M) (w : List M → ℝ) (a : ℝ) :=
  ∀ i, budgetF (W i) (fees w) ≤ a

theorem Mass.le (hW : Mass W w a) (ha : a ≤ b) : Mass W w b := fun i => (hW i).trans ha

theorem Mass.lower (hW : Mass W w a) (hv : ∀ m, v m ≤ w m) : Mass W v a :=
  fun i => (budgetF_mono _ fun _ _ => hv _).trans (hW i)

theorem Mass.rebate (hW : Mass W w a) (hb : 0 ≤ b) (hv : ∀ m, v m ≤ b*w m) :
    Mass W v (b*a) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hW i) hb)
  rw [← budgetF_mul]
  exact budgetF_mono _ fun _ _ => hv _

theorem Mass.add (hw : ∀ m, 0 ≤ w m) (hW : Mass W w a) (hZ : Mass Z w b) :
    Mass (W+Z) w (a+b) :=
  fun i => (budgetF_add _ _ fun _ => hw _).trans (add_le_add (hW i) (hZ i))

def ticket (q : ℝ) (m : List M) := q^m.length

theorem Lines.mass (hw : Lines W d q a) (hd : Travel d) (hq : 0 < q) :
    Mass W (ticket q) a := by
  intro i
  refine le_trans ?_ (hw i)
  exact budgetF_mono _ fun k _ => le_mul_of_one_le_right (pow_nonneg hq.le _)
    (le_add_of_nonneg_right (hd.nn _ _))

variable [Fintype I]

theorem Mass.left (hW : Mass W w a) (hw : ∀ m, 0 ≤ w m) (ha : 0 ≤ a)
    (hb : ‖A‖ ≤ b) : Mass (onLeft A W) w (b*a) := by
  intro i
  refine (budgetF_sum _ _ (fun _ => hw _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Mesh.row_le A i).trans hb) ha)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [budgetF_scale]
  exact mul_le_mul_of_nonneg_left (hW j) (abs_nonneg _)

theorem Mass.right (hW : Mass W w a) (hw : ∀ m, 0 ≤ w m)
    (hb : ‖A‖ ≤ b) : Mass (onRight W A) w (b*a) := by
  intro i
  refine (budgetF_bind _ _ (fun _ => hw _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hW i) ((norm_nonneg _).trans hb))
  rw [← budgetF_mul]
  apply budgetF_mono
  intro k _
  refine (budgetF_sum _ _ (fun _ => hw _)).trans ?_
  simp only [budgetF_single,fees,← sum_mul]
  exact mul_le_mul_of_nonneg_right ((Mesh.row_le A _).trans hb) (hw _)

theorem Mass.left_one (hW : Mass W w a) (hw : ∀ m, 0 ≤ w m)
    (ha : 0 ≤ a) (hb : ‖A‖ ≤ 1) : Mass (onLeft A W) w a :=
  (hW.left hw ha hb).le (one_mul a).le

theorem Mass.right_one (hW : Mass W w a) (hw : ∀ m, 0 ≤ w m)
    (hb : ‖A‖ ≤ 1) : Mass (onRight W A) w a :=
  (hW.right hw hb).le (one_mul a).le

theorem Mass.both (hW : Mass W w a) (hw : ∀ m, 0 ≤ w m)
    (ha : 0 ≤ a) (hb : ‖A‖ ≤ 1) : Mass (Reduction.both A W) w a :=
  (hW.right_one hw hb).left_one hw ha hb

end Reduction

end Kondo
