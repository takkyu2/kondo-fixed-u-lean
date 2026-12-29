module

public import Kondo.GlowMove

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

variable {V : Type} [Fintype V] {l : Pick V n} {z : Lab V}

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

theorem Clear.mark_cost (h : Clear z g n) (d : Dir) (i : Strand V n) :
    |z.chargeMark n d i| ≤ z.mass*g := by
  rw [Lab.chargeMark,abs_mul,coeff_abs]
  refine (mul_le_mul (div_le_div_of_nonneg_right h.coupling (by norm_num : (0:ℝ) ≤ 4))
    (h.mark _) (abs_nonneg _) (div_nonneg h.pos.le (by norm_num))).trans_eq ?_
  ring

theorem Lab.error_flip (z : Lab V) (n : ℕ) :
    (z.errorPair n)ᵀ = -z.errorPair n := by
  have hf : (Matrix.of (z.F n))ᵀ = -Matrix.of (z.F n) := Matrix.ext z.flip
  rw [errorPair,res,transpose_sub,z.signal_flip,transpose_sub,z.pairs_flip,
    transpose_smul,hf,smul_neg]
  abel

set_option exponentiation.threshold 2048 in
theorem Clear.signal_low (h : Clear z g n) {P : Pane V n}
    (hp : Pass (z.dt n) level₁ (Matrix.of (z.F n)) P) :
    Cells (P*z.signalPair n*Pᵀ) (z.mass*g/2^82) := by
  rw [z.signal_swirl]
  exact (hp.quadratic (z.pos h.count) turns h.mark_cost
    (mul_pos z.mass_pos h.pos).le).mono (by unfold level₁;linarith only [mul_pos z.mass_pos h.pos])

end Chrono

end Reduction

end Kondo
