module

public import Kondo.GlowExtra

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

theorem swirl_scale (σ : Dir → Equiv.Perm I) (w : Dir → I → ℝ) (dt : ℝ)
    (A : Matrix I I ℝ) :
    swirl σ w (dt • A) (dt • A) = (dt*dt) • swirl σ w A A := by
  ext i j
  simp only [swirl,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Pass.quadratic (h : Pass dt s F P) (ht : 0 < dt)
    (σ : Dir → Equiv.Perm I) {w : Dir → I → ℝ}
    (hw : ∀ d i, |w d i| ≤ b) (hb : 0 ≤ b) :
    Cells (P * ((-dt) • swirl σ w F F) * Pᵀ) (198*s^2*b) := by
  have hh := swirl_cost σ hw hb h.square
  rw [swirl_scale] at hh
  rw [mul_smul_comm,smul_mul_assoc,swirl_left,swirl_right]
  intro i j
  have he := hh i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (mul_pos ht ht)] at he
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_neg,abs_of_pos ht]
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith only [he])

end Chrono

end Reduction

end Kondo
