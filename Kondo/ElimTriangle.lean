module

public import Kondo.ElimSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Noise

variable {I M L D : Type} {w v : D → ℝ} {a b c : ℝ} {p q : D →₀ ℝ}

theorem budgetF_add (p q : D →₀ ℝ) (h : ∀ i, 0 ≤ w i) :
    budgetF (p+q) w ≤ budgetF p w + budgetF q w := by
  let S := p.support ∪ q.support
  have he (v : D →₀ ℝ) (hv : v.support ⊆ S) :
      budgetF v w = ∑ i ∈ S, |v i| * w i :=
    v.sum_of_support_subset hv _ (fun _ _ => by simp)
  rw [he _ Finsupp.support_add,he p subset_union_left,he q subset_union_right,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [Finsupp.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (h i)

theorem budgetF_sum (S : Finset L) (p : L → D →₀ ℝ) (h : ∀ i, 0 ≤ w i) :
    budgetF (∑ i ∈ S, p i) w ≤ ∑ i ∈ S, budgetF (p i) w := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (budgetF_add _ _ h).trans (add_le_add le_rfl ih)

def bindF (p : D →₀ ℝ) (f : D → L →₀ ℝ) : L →₀ ℝ :=
  ∑ i ∈ p.support, p i • f i

theorem evalF_bind (p : D →₀ ℝ) (f : D → L →₀ ℝ) (w : L → ℝ) :
    evalF (bindF p f) w = evalF p (fun i => evalF (f i) w) := by
  simp only [evalF_sum,bindF,evalF_scale]
  rfl

theorem budgetF_bind (p : D →₀ ℝ) (f : D → L →₀ ℝ) {w : L → ℝ} (h : ∀ i, 0 ≤ w i) :
    budgetF (bindF p f) w ≤ budgetF p (fun i => budgetF (f i) w) := by
  refine (budgetF_sum _ _ h).trans_eq ?_
  simp only [budgetF_scale]
  rfl

theorem budgetF_dual (h : ∀ i, 0 ≤ w i)
    (hb : ∀ v, (∀ i, |v i| ≤ w i) → |evalF p v| ≤ a) : budgetF p w ≤ a := by
  let v (i : D) := if 0 ≤ p i then w i else -w i
  have hv (i : D) : |v i| ≤ w i := by unfold v;split <;> simp [abs_of_nonneg (h i)]
  have he : evalF p v = budgetF p w := by
    refine Finsupp.sum_congr ?_
    intro i _
    unfold v
    split
    next hi => rw [abs_of_nonneg hi]
    next hi => rw [abs_of_neg (not_le.mp hi),neg_mul,mul_neg]
  rw [← he]
  exact (le_abs_self _).trans (hb v hv)

end Reduction

end Kondo
