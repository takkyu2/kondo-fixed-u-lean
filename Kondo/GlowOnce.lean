module

public import Kondo.GlowHigh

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

def swirl (σ : Dir → Equiv.Perm I) (w : Dir → I → ℝ) (A B : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun x y => ∑ a, ∑ i, A x i * B y (σ a i) * w a i

variable {σ : Dir → Equiv.Perm I} {w : Dir → I → ℝ}

theorem swirl_left (σ : Dir → Equiv.Perm I) (w : Dir → I → ℝ) (P A B : Matrix I I ℝ) :
    P*swirl σ w A B = swirl σ w (P*A) B := by
  ext x y
  simp only [swirl,Matrix.mul_apply,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem swirl_right (σ : Dir → Equiv.Perm I) (w : Dir → I → ℝ) (A B P : Matrix I I ℝ) :
    swirl σ w A B * Pᵀ = swirl σ w A (P*B) := by
  ext x y
  simp only [swirl,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,
    Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem swirl_flip (h : ∀ a i, σ a (σ a i) = i) (hw : ∀ a i, w a (σ a i) = -w a i)
    (A : Matrix I I ℝ) :
    (swirl σ w A A)ᵀ = -swirl σ w A A := by
  ext x y
  simp only [swirl,Matrix.transpose_apply,Matrix.of_apply,Matrix.neg_apply,← sum_neg_distrib]
  apply sum_congr rfl
  intro d _
  apply Equiv.sum_comp (σ d) _ |>.symm.trans
  refine sum_congr rfl fun i _ => ?_
  rw [h,hw]
  ring

end Chrono

end Reduction

end Kondo
