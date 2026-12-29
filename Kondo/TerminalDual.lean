module

public import Kondo.TerminalScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I : Type} [Fintype I] [DecidableEq I]
  {F : ℝ → Matrix I I ℝ} {C W H A B : Matrix I I ℝ}
  {x y : I → ℝ} {a c s t b l M δ : ℝ}


def oppositePane (F : ℝ → Matrix I I ℝ) (t : ℝ) := 1 - F (1/t)

theorem Screens.dual_shift (p : Screens F) (ht : 0 < t) :
    oppositePane F t = (1/16:ℝ) • oppositePane F (4*t) +
      (15/16:ℝ) • (oppositePane F t * oppositePane F (4*t)) := by
  have hx := p.step (show 0 < 1/(4*t) by positivity)
  rw [show 4*(1/(4*t)) = 1/t by field_simp] at hx
  unfold oppositePane
  simp only [sub_mul,one_mul,mul_sub,mul_one]
  linear_combination (norm := module) (1:ℝ) • hx

theorem Terminal.high_windows (h : Terminal F C W s b) :
    Windows (oppositePane F) (C * W) b := by
  have hb := h.time
  obtain ⟨c,hc,hd⟩ := h.tail
  refine ⟨hb,?_,⟨c,hc,fun t ht _ => (hd (1/t) (by positivity)).trans_eq (by field_simp)⟩,
    ?_,?_,fun _ ht => h.pane.dual_shift ht,?_,?_⟩
  · intro t ht
    refine (norm_sub_le ..).trans ?_
    have h1 : ‖(1 : Matrix I I ℝ)‖ ≤ 1 := by
      apply Mesh.from_rows zero_le_one
      intro i
      simp [Matrix.one_apply,apply_ite abs]
    linarith only [h1,h.pane.norm (by positivity : 0 < 1/t)]
  · intro t ht
    rw [oppositePane,sub_mul,mul_sub,one_mul,mul_one,h.commute (by positivity : 0 < 1/t)]
  · intro t l ht hl
    unfold oppositePane
    simp only [sub_mul,mul_sub,one_mul,mul_one,h.pane.comm
      (by positivity : 0 < 1/t) (by positivity : 0 < 1/l)]
    abel
  · intro t ht _
    have hp : 0 < 1/t := by positivity
    simp only [oppositePane,sub_sub_cancel]
    rw [← mul_assoc,show (1-F (1/t)) * C = C * (1-F (1/t)) by
      rw [sub_mul,mul_sub,one_mul,mul_one,h.free _ hp],mul_assoc _ W]
    exact (Mesh.product_norm (h.high _ hp) (h.low _ (by positivity))).trans (by field_simp;norm_num)
  simp only [oppositePane,sub_sub_cancel,mul_assoc]
  exact (Mesh.product_norm h.whole (h.low _ (by positivity))).trans (by field_simp;norm_num)

end Reduction

end Kondo
