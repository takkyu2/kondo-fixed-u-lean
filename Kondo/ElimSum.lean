module

public import Kondo.WickDual
public import Kondo.NoiseClose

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

def evalF (g : D →₀ ℝ) (v : D → ℝ) := g.sum fun i r => r*v i
def budgetF (g : D →₀ ℝ) (w : D → ℝ) := g.sum fun i r => |r| * w i

theorem evalF_abs (g : D →₀ ℝ) {f : D → ℝ} (h : ∀ i ∈ g.support, |f i| ≤ w i) :
    |evalF g f| ≤ budgetF g w := by
  unfold evalF budgetF Finsupp.sum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun i hi => by rw [abs_mul];exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem evalF_single (i : D) (r : ℝ) (w : D → ℝ) :
    evalF (Finsupp.single i r) w = r*w i := Finsupp.sum_single_index (zero_mul _)

theorem evalF_add (p q : D →₀ ℝ) (w : D → ℝ) :
    evalF (p+q) w = evalF p w + evalF q w :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem evalF_scale (a : ℝ) (p : D →₀ ℝ) (w : D → ℝ) :
    evalF (a • p) w = a*evalF p w := by
  rw [evalF,Finsupp.sum_smul_index (fun i => zero_mul _)]
  simp only [evalF,Finsupp.sum,mul_assoc,Finset.mul_sum]

@[simp] theorem evalF_zero (w : D → ℝ) : evalF 0 w = 0 := by simp [evalF]

def probeF (w : D → ℝ) : (D →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun p := evalF p w
  map_add' p q := evalF_add p q w
  map_smul' a p := evalF_scale a p w

theorem evalF_sum (S : Finset L) (p : L → D →₀ ℝ) (w : D → ℝ) :
    evalF (∑ i ∈ S, p i) w = ∑ i ∈ S, evalF (p i) w := map_sum (probeF w) p S

theorem budgetF_nn (p : D →₀ ℝ) (h : ∀ i, 0 ≤ w i) : 0 ≤ budgetF p w :=
  sum_nonneg (s := p.support) fun i _ => mul_nonneg (abs_nonneg _) (h i)

theorem budgetF_mono (p : D →₀ ℝ) (h : ∀ i ∈ p.support, v i ≤ w i) :
    budgetF p v ≤ budgetF p w :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem budgetF_mul (p : D →₀ ℝ) (a : ℝ) (w : D → ℝ) :
    budgetF p (fun i => a*w i) = a*budgetF p w := by
  simp only [budgetF,Finsupp.sum,Finset.mul_sum,mul_left_comm a]

theorem budgetF_single (i : D) (r : ℝ) (w : D → ℝ) :
    budgetF (Finsupp.single i r) w = |r| * w i := by
  exact Finsupp.sum_single_index (by simp)

theorem budgetF_scale (p : D →₀ ℝ) (a : ℝ) (w : D → ℝ) :
    budgetF (a • p) w = |a| * budgetF p w := by
  rw [budgetF,Finsupp.sum_smul_index (fun i => by simp)]
  simp only [budgetF,Finsupp.sum,Finset.mul_sum,abs_mul,mul_assoc]

@[simp] theorem budgetF_zero (w : D → ℝ) : budgetF 0 w = 0 := by simp [budgetF]

end Reduction

end Kondo
