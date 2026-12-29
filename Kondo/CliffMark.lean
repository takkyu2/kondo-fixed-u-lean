module

public import Kondo.GlowShade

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

variable {V : Type} [Fintype V] {n : ℕ} {z : Lab V} {g : ℝ}
  {l : Pick V n} {W : List (Strand V n)}

set_option exponentiation.threshold 2048

theorem Lab.res_flip (z : Lab V) (l : Pick V n) : (z.res l)ᵀ = -z.res l := by
  have hf : (Matrix.of (z.F n))ᵀ = -(Matrix.of (z.F n)) := Matrix.ext z.flip
  rw [Lab.res,transpose_sub,z.pairs_flip,transpose_smul,hf,smul_neg]
  abel

theorem Clear.initial_pair (h : Clear z g n) (hl : l.length ≤ 2) :
    Cells (z.res l) z.mass := by
  obtain ⟨P,hP⟩ := h.one
  have hp := z.mass_pos
  have hh := hP.high.error (z.bare_rule l) (h.source_base hl) (by positivity)
  have hb : |z.value l []| ≤ 8*z.mass := by
    refine (h.safe.1 l [] (by norm_num)).trans ?_
    simp only [List.length_nil,pow_zero,mul_one]
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
    linarith only [mul_le_mul_of_nonneg_left he hp.le]
  have hd : Cells (P*z.res l*Pᵀ) (z.mass/2^172 + 8*z.mass*(1/2^187)) := by
    rw [Lab.res,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc]
    exact (hP.mixed l hl).sub ((hP.bare.right hP.high.mask (by positivity)).scale hb)
  exact (hh.corners (z.res_flip l) hP.high.mask (by unfold level₂;positivity)
    hd).mono (by unfold level₂;linarith only [hp])

theorem Clear.mark_bound (h : Clear z g n) (hl : l.length ≤ 2) (i j : Strand V n) :
    |z.value l [i,j]| ≤ (1 + 2*2^l.length)*z.mass := by
  have hb : |z.value l []| ≤ 2*z.mass * 2^l.length := by
    simpa using h.safe.1 l [] (by norm_num)
  have hc : Cells (Matrix.of (z.F n)) 1 := z.free_unit h.count
  have hh := (h.initial_pair hl).add (hc.scale hb)
  rw [Lab.res,sub_add_cancel] at hh
  exact (hh i j).trans_eq (by ring)

end Chrono

end Reduction

end Kondo
