module

public import Kondo.TerminalClose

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


/-- C is the free covariance times the time step. W is the unmarked,
one-field coefficient. Their product is only estimated after localization. -/
structure Terminal (F : ℝ → Matrix I I ℝ) (C W : Matrix I I ℝ) (s b : ℝ) : Prop where
  pane : Screens F
  scale : 0 < s
  time : 0 < b
  smooth : ∃ c, 0 ≤ c ∧ ∀ t, 0 < t → ‖F t‖ ≤ c*t
  tail : ∃ c, 0 ≤ c ∧ ∀ t, 0 < t → ‖1-F t‖ ≤ c/t
  free : ∀ t, 0 < t → C * F t = F t * C
  wire : ∀ t, 0 < t → W * F t = F t * W
  whole : ‖C‖ ≤ 2^14*b
  high : ∀ t, 0 < t → ‖C * (1-F t)‖ ≤ 2^14/t
  raw : ‖W‖ ≤ s/2^26
  low : ∀ t, 0 < t → ‖W * F t‖ ≤ t/2^26

theorem Terminal.commute (h : Terminal F C W s b) (ht : 0 < t) :
    F t * (C * W) = C * W * F t := by
  rw [← mul_assoc,← h.free _ ht,mul_assoc,← h.wire _ ht,mul_assoc]

theorem Terminal.low_windows (h : Terminal F C W s b) : Windows F (C * W) s := by
  obtain ⟨c,hc,hd⟩ := h.smooth
  refine ⟨h.scale,fun _ ht => (h.pane.norm ht).trans (by norm_num),⟨c,hc,fun t ht _ => hd t ht⟩,
    fun _ ht => h.commute ht,fun _ _ hu hv => h.pane.comm hu hv,?_,?_,?_⟩
  · intro t ht
    conv_lhs => rw [h.pane.step ht,h.pane.comm (by positivity : 0 < 4*t) ht]
  · intro t ht _
    have hp : 0 < t/64 := by positivity
    have he : F t * (C * W) * (1-F (t/64)) = C * (1-F (t/64)) * (W * F t) := by
      have hh : W * F t * F (t/64) = F (t/64) * (W * F t) := by
        rw [mul_assoc,h.pane.comm ht hp,← mul_assoc,h.wire _ hp,mul_assoc]
      rw [h.commute ht,mul_assoc C W,mul_assoc,mul_sub,mul_one,hh,
        mul_sub C,mul_sub C,mul_one,sub_mul,mul_assoc]
    rw [he]
    exact (Mesh.product_norm (h.high _ hp) (h.low _ ht)).trans (by field_simp; norm_num)
  have hs := h.scale
  have hp : 0 < s/64 := by positivity
  rw [mul_assoc,show W * (1-F (s/64)) = (1-F (s/64)) * W by
    rw [mul_sub,sub_mul,one_mul,mul_one,h.wire _ hp],← mul_assoc]
  exact (Mesh.product_norm (h.high _ hp) h.raw).trans (by field_simp; norm_num)

end Reduction

end Kondo
