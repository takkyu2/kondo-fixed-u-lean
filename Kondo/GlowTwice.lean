module

public import Kondo.GlowOnce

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

theorem twin_sum (σ : Equiv.Perm I) (f : I → ℝ) (hw : ∀ i, |f i| ≤ b)
    (hb : 0 ≤ b) (h : Mesh.Rows A a) (x y : I) :
    |∑ i, A x i * A y (σ i) * f i| ≤ a*b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ((A x i ^ 2 + A y (σ i) ^ 2)/2)*b := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      refine mul_le_mul (le_of_sub_nonneg ?_) (hw i) (abs_nonneg _) (by positivity)
      rw [abs_mul]
      nlinarith only [sq_abs (A x i),sq_abs (A y (σ i)),sq_nonneg (|A x i| - |A y (σ i)|)]
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_div,sum_add_distrib,
        Equiv.sum_comp σ (fun i => A y i ^ 2)]
      exact mul_le_mul_of_nonneg_right (by linarith only [h x,h y]) hb

theorem swirl_cost (σ : Dir → Equiv.Perm I) {f : Dir → I → ℝ}
    (hw : ∀ d i, |f d i| ≤ b) (hb : 0 ≤ b) (h : Mesh.Rows A a) :
    Cells (swirl σ f A A) (3*a*b) := by
  intro x y
  rw [swirl,Matrix.of_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ =>
    twin_sum (σ d) _ (hw d) hb h x y).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Dir = 3 by rfl]
  push_cast
  ring

end Chrono

end Reduction

end Kondo
