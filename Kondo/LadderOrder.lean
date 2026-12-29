module

public import Kondo.LadderMass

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

def restrictW (e : List M → Prop) (W : I → Wire I M) (i : I) :=
  (W i).filter (fun k => e k.1)

omit [Fintype I] in
theorem restrict_at (e : List M → Prop) (W : I → Wire I M) (i : I) (k : Link I M) :
    restrictW e W i k = if e k.1 then W i k else 0 := Finsupp.filter_apply _ _ _

omit [Fintype I] in
theorem restrict_section (e : List M → Prop) (W : I → Wire I M) (m : List M) :
    sectionAt (restrictW e W) m = if e m then sectionAt W m else 0 := by
  ext i j
  simp only [sectionAt,Matrix.of_apply,restrict_at]
  split <;> rfl

theorem restrict_left (e : List M → Prop) (W : I → Wire I M) (A : Matrix I I ℝ) :
    onLeft A (restrictW e W) = restrictW e (onLeft A W) := by
  apply section_ext
  intro m
  simp only [section_left,restrict_section]
  split <;> simp

theorem restrict_right (e : List M → Prop) (W : I → Wire I M) (A : Matrix I I ℝ) :
    onRight (restrictW e W) A = restrictW e (onRight W A) := by
  apply section_ext
  intro m
  simp only [section_right,restrict_section]
  split <;> simp

omit [Fintype I] in
theorem Mass.restrict (hw : ∀ m, 0 ≤ w m) (h : Mass W w a) (e : List M → Prop) :
    Mass (restrictW e W) w a := fun i =>
  (budgetF_part _ _ fun _ => hw _).trans (h i)

def plainW (W : I → Wire I M) := restrictW (· = []) W
def taggedW (W : I → Wire I M) := restrictW (· ≠ []) W

omit [Fintype I] in
theorem wire_parts (W : I → Wire I M) : plainW W + taggedW W = W := by
  funext i
  ext k
  simp only [Pi.add_apply,Finsupp.add_apply,plainW,taggedW,restrict_at]
  by_cases h : k.1 = [] <;> simp [h]

omit [Fintype I] in
theorem Mass.tagged (h : Mass W w a) (hw : ∀ m, 0 ≤ w m)
    (hb : 0 ≤ b) (hv : ∀ m, m ≠ [] → v m ≤ b*w m) :
    Mass (taggedW W) v (b*a) := by
  intro i
  rw [taggedW,restrictW,budgetF_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) hb)
  rw [← budgetF_mul]
  apply budgetF_mono
  intro k _
  by_cases he : k.1 = []
  · simp [fees,he,mul_nonneg hb (hw [])]
  simpa [fees,he] using hv _ he

end Reduction

end Kondo
