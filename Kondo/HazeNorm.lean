module

public import Kondo.HazeCycle

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas

variable {I V : Type} [Fintype I] [Fintype V] {A B Z : Matrix I I ℝ}
  {a b c d e dt s t T : ℝ} {m n : ℕ} {E : Levels (oneBody (cubeJ m))}

theorem size_convex (w : I → ℝ) (X : I → V → ℝ) :
    size (fun j => ∑ i, w i * X i j) ≤ ∑ i, |w i| * size (X i) := by
  let y := fun j => ∑ i, w i * X i j
  have hn : 0 ≤ ∑ i, |w i| * size (X i) :=
    sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (nonneg _)
  show size y ≤ _
  rcases (nonneg y).eq_or_lt with h|h
  · exact h.symm.le.trans hn
  apply le_of_mul_le_mul_right _ h
  have he : y ⬝ᵥ y = ∑ i, w i * (X i ⬝ᵥ y) := by
    rw [dotProduct]
    change ∑ j, (∑ i, w i * X i j) * y j = _
    simp only [Finset.sum_mul,dotProduct,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  rw [← sq,← dot_sq,he,Finset.sum_mul]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dot_le _ _) (abs_nonneg _)

theorem convex_bound (ha : schur A ≤ 1)
    (X : I → V → ℝ) (hb : ∀ i, size (X i) ≤ b) (i : I) :
    size (fun j => ∑ k, A i k * X k j) ≤ b := by
  have hn := (nonneg _).trans (hb i)
  refine (size_convex (A i) X).trans ?_
  refine (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hn ((Mesh.schur_row _ _).trans ha)

end Chrono

end Reduction

end Kondo
