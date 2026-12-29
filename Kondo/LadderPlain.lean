module

public import Kondo.LadderOrder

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

theorem plain_cost (W : I → Wire I M) (l : Link I M → ℝ) (i : I) :
    budgetF (plainW W i) l = ∑ j, |unmarked W i j| * l ([],j) := by
  let e : I ↪ Link I M := ⟨fun j => ([],j),by intro x y; simp⟩
  have hs : (plainW W i).support ⊆ univ.map e := by
    intro k hk
    have hu : k.1 = [] := by
      by_contra hn
      apply Finsupp.mem_support_iff.mp hk
      rw [plainW,restrict_at]
      exact ite_eq_right hn
    exact mem_map.mpr ⟨k.2,mem_univ _,by simp [e,← hu]⟩
  unfold budgetF
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp),sum_map]
  apply sum_congr rfl
  intro j _
  change |plainW W i ([],j)| * l ([],j) = _
  rw [plainW,restrict_at,ite_eq_left rfl]
  rfl

theorem plain_mass (h : w [] = 1) (W : I → Wire I M) (i : I) :
    budgetF (plainW W i) (fees w) = ∑ j, |unmarked W i j| := by
  rw [plain_cost]
  simp [fees,h]

theorem Mass.unmarked (hW : Mass W w a) (ha : 0 ≤ a) (hw : ∀ m, 0 ≤ w m)
    (h : w [] = 1) : ‖Reduction.unmarked W‖ ≤ a := by
  apply Mesh.from_rows ha
  intro i
  rw [← plain_mass h]
  exact hW.restrict hw (· = []) i

theorem mass_of_unmarked (hv : ‖unmarked W‖ ≤ a) (h : w [] = 1) :
    Mass (plainW W) w a := by
  intro i
  rw [plain_mass h]
  exact (Mesh.row_le _ _).trans hv

theorem Mass.split (hw : ∀ m, 0 ≤ w m) (h : w [] = 1)
    (hu : ‖Reduction.unmarked W‖ ≤ a) (ht : Mass (taggedW W) w b) :
    Mass W w (a+b) := by
  simpa only [wire_parts] using Mass.add hw (mass_of_unmarked hu h) ht

theorem unmarked_left (A : Matrix I I ℝ) (W : I → Wire I M) :
    unmarked (onLeft A W) = A * unmarked W := section_left _ _ _

theorem unmarked_right (W : I → Wire I M) (A : Matrix I I ℝ) :
    unmarked (onRight W A) = unmarked W * A := section_right _ _ _

theorem unmarked_both (A : Matrix I I ℝ) (W : I → Wire I M) :
    unmarked (both A W) = A * unmarked W * A := section_both _ _ _

end Reduction

end Kondo
