module

public import Kondo.CreekPair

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

set_option exponentiation.threshold 2048

theorem Clear.coarse_res (h : Clear z g n) :
    Cells (z.res (n:=n) []) (2^47*z.mass*g) := by
  obtain ⟨P,hp⟩ := h.mid
  have hb := mul_pos z.mass_pos h.pos
  have hh := hp.pass.error (z.bare_rule []) h.source0 (by have := z.mass_pos; have := h.pos; positivity)
  have hf := (((z.free_cells h.count).left hp.pass.mask (by norm_num)).right hp.pass.mask
    (by norm_num)).scale h.tiny
  have hl : Cells (P*z.res (n:=n) []*Pᵀ) (2^41*z.mass*g + z.mass*g/2^110*16) := by
    rw [Lab.res,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc]
    exact hp.pairs.sub hf
  have := z.mass_pos
  have := h.pos
  exact (hh.corners (z.res_flip []) hp.pass.mask (by unfold middleScale;positivity)
    hl).mono (by unfold middleScale;linarith only [hb])

theorem Clear.coarse (h : Clear z g n) :
    Cells (z.pairs (n:=n) []) (2^48*z.mass*g) := by
  have hh := h.coarse_res.add ((z.free_cells h.count).scale h.tiny)
  rw [Lab.res,sub_add_cancel] at hh
  exact hh.mono (by linarith only [mul_pos z.mass_pos h.pos])

end Chrono

end Reduction

end Kondo
