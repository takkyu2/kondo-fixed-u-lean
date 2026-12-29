module

public import Kondo.GlowEven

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

theorem Clear.low_error (h : Clear z g n) {P : Pane V n}
    (hp : Pass (z.dt n) level₁ (Matrix.of (z.F n)) P)
    (hP : Cells (P*z.pairs (n:=n) []*Pᵀ) (z.mass*g/2^82)) :
    Cells (P*z.errorPair n*Pᵀ) (z.mass*g/2^80) := by
  have hb := mul_pos z.mass_pos h.pos
  have hh := (((z.free_cells h.count).left hp.mask (by norm_num)).right hp.mask
    (by norm_num)).scale h.tiny
  rw [Lab.errorPair,Lab.res,mul_sub,mul_sub,mul_smul_comm,sub_mul,sub_mul,smul_mul_assoc]
  exact ((hP.sub hh).sub (h.signal_low hp)).mono (by linarith only [hb])

set_option exponentiation.threshold 2048 in
theorem Clear.precise (h : Clear z g n) :
    Cells (z.errorPair n) (15*z.mass*g/2^82) := by
  obtain ⟨P,hp,hP⟩ := h.two
  have hb := mul_pos z.mass_pos h.pos
  have hm := z.mass_pos
  have hg := h.pos
  have he := hp.error (z.error_rule n) h.twice (by positivity)
  exact (he.corners (z.error_flip n) hp.mask (by unfold level₁;positivity)
    (h.low_error hp hP)).mono (by unfold level₁;linarith only [hb])

end Chrono

end Reduction

end Kondo
