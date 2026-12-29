module

public import Kondo.CreekFour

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

set_option exponentiation.threshold 2048 in
theorem Clear.once (h : Clear z g n) (d : Token (Slot V n)) :
    Cells (z.res [d]) (21*z.mass/2^174) := by
  obtain ⟨P,hP⟩ := h.one
  have hp := z.mass_pos
  have hh := hP.high.error (z.bare_rule [d]) (h.source d) (by positivity)
  have hl : Cells (P*z.res [d]*Pᵀ) (z.mass/2^172 + 4*z.mass*(1/2^187)) := by
    rw [Lab.res,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc]
    exact (hP.mixed [d] (by norm_num)).sub ((hP.bare.right hP.high.mask (by positivity)).scale (h.mark d))
  exact (hh.corners (z.res_flip [d]) hP.high.mask (by unfold level₂;positivity)
    hl).mono (by unfold level₂;linarith only [hp])

def Lab.spinPart (z : Lab V) (n : ℕ) : Pane V n :=
  Matrix.of fun i j => ∑ a : Dir, coeff z.g a i *
    (z.value [(i.2.1,a)] [] * z.F n (turn a i) j)

theorem delta_spin (z : Lab V) (i j : Strand V n) :
    (z.exchangePart (n:=n) [] - z.spinPart n) i j =
      ∑ a : Dir, coeff z.g a i * z.res [(i.2.1,a)] (turn a i) j := by
  simp only [Lab.exchangePart,Lab.spinPart,Lab.res,Lab.pairs,Matrix.sub_apply,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib]

end Chrono

end Reduction

end Kondo
