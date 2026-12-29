module

public import Kondo.TerminalDual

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


/-- A left inverse suffices for the field equation. -/
def dressing (C W : Matrix I I ℝ) := (1-C*W)⁻¹

theorem Terminal.unit (h : Terminal F C W s b) : IsUnit (1-C*W).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro u v he
  have hx : (1-C*W) *ᵥ (u-v) = 0 := by rw [mulVec_sub,he,sub_self]
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at hx
  have hu : WindowBound (oppositePane F) b 0 0 := by simp [WindowBound]
  have hn := h.high_windows.close (x:=u-v) (by rw [zero_add];exact hx) hu le_rfl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hn))

theorem Terminal.left (h : Terminal F C W s b) :
    dressing C W * (1-C*W) = 1 := Matrix.nonsing_inv_mul _ h.unit

theorem Terminal.solution (h : Terminal F C W s b) (y : I → ℝ) :
    dressing C W *ᵥ y = y + (C*W) *ᵥ (dressing C W *ᵥ y) := by
  have hv := congrArg (fun A : Matrix I I ℝ => A *ᵥ y) (Matrix.mul_nonsing_inv _ h.unit)
  change ((1-C*W)*dressing C W) *ᵥ y = (1 : Matrix I I ℝ) *ᵥ y at hv
  rw [← mulVec_mulVec,sub_mulVec,one_mulVec,one_mulVec] at hv
  exact sub_eq_iff_eq_add.mp hv

theorem Terminal.row (h : Terminal F C W s b) : ‖dressing C W * C‖ ≤ 2^16*b := by
  have hb := h.time
  apply Mesh.from_vec (by positivity)
  intro v i
  have hu : WindowBound (oppositePane F) b (2^15*‖v‖) (C *ᵥ v) := by
    refine ⟨(mv_le h.whole le_rfl).trans_eq (by ring),?_⟩
    intro t ht
    rw [oppositePane,mulVec_mulVec,show (1-F (1/t)) * C = C * (1-F (1/t)) by
      rw [sub_mul,mul_sub,one_mul,mul_one,h.free _ (by positivity)]]
    refine (mv_le (h.high _ (by positivity)) le_rfl).trans ?_
    rw [div_div_eq_mul_div,div_one]
    linarith only [mul_nonneg ht.le (norm_nonneg v)]
  rw [← mulVec_mulVec]
  exact (Mesh.at_le _ _).trans ((h.high_windows.close (h.solution _) hu
    (by positivity)).trans_eq (by ring))

end Reduction

end Kondo
