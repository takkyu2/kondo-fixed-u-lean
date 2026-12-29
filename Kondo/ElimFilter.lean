module

public import Kondo.ElimTriangle

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Noise

variable {D : Type} {w v : D → ℝ} {P : D →₀ ℝ} {a : ℝ}

theorem evalF_filter (s : D → Prop) [DecidablePred s] (p : D →₀ ℝ) (w : D → ℝ) :
    evalF (p.filter s) w = evalF p (fun i => if s i then w i else 0) := by
  simp only [evalF,Finsupp.sum,Finsupp.support_filter,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [Finsupp.filter_apply]
  split <;> simp

theorem budgetF_filter (s : D → Prop) [DecidablePred s] (p : D →₀ ℝ) (w : D → ℝ) :
    budgetF (p.filter s) w = budgetF p (fun i => if s i then w i else 0) := by
  simp only [budgetF,Finsupp.sum,Finsupp.support_filter,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [Finsupp.filter_apply]
  split <;> simp

theorem budgetF_part (s : D → Prop) [DecidablePred s] (p : D →₀ ℝ) (hw : ∀ i, 0 ≤ w i) :
    budgetF (p.filter s) w ≤ budgetF p w := by
  rw [budgetF_filter]
  apply budgetF_mono
  intro i _
  split
  · exact le_rfl
  exact hw i

theorem budgetF_split (s : D → Prop) [DecidablePred s] (p : D →₀ ℝ) (w : D → ℝ) :
    budgetF (p.filter s) w + budgetF (p.filter (fun i => ¬s i)) w = budgetF p w := by
  rw [budgetF_filter,budgetF_filter]
  simp only [budgetF,Finsupp.sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : s i <;> simp [h]

end Reduction

end Kondo
