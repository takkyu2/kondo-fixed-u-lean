module

public import Kondo.TerminalSquare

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
  {x y : I → ℝ} {a c s t b l M dt δ : ℝ}

omit [DecidableEq I] in
theorem row_euclidean (hs : 0 < s) (hd : 0 < dt) (h : Mesh.Rows A (36*dt*s^4)) (v : I → ℝ) :
    ‖A *ᵥ v‖ ≤ 6*Real.sqrt dt*size v*s^2 := by
  have hv := nonneg v
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 6*Real.sqrt dt*size v*s^2)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hu : size (A i) ≤ 6*Real.sqrt dt*s^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [size_sq,mul_pow,mul_pow,Real.sq_sqrt hd.le]
    exact (h i).trans_eq (by ring)
  exact (dot_le (A i) v).trans ((mul_le_mul_of_nonneg_right hu hv).trans_eq (by ring))

theorem Terminal.vectors (h : Terminal F C W s b) (hd : 0 < dt)
    (hR : ∀ t, 0 < t → Mesh.Rows (F t * F t) (36*dt*t^4)) :
    Mesh.Rows (dressing C W * (F s * F s)) (96^2*dt*s^4) := by
  have hs := h.scale
  have ha (v : I → ℝ) :
      ‖(dressing C W * (F s * F s)) *ᵥ v‖ ≤ 96*Real.sqrt dt*s^2*size v := by
    have hv := nonneg v
    have he : WindowBound F s (8*(6*Real.sqrt dt*size v)*s) ((F s * F s) *ᵥ v) := by
      apply h.pane.square_to_single (by positivity) hs (row_euclidean hs hd (hR _ hs) v)
      intro t ht
      have hc : (F t * F t) * (F s * F s) = (F s * F s) * (F t * F t) := by
        have hu : Commute (F t) (F s) := h.pane.comm ht hs
        exact (hu.mul_left hu).mul_right (hu.mul_left hu)
      rw [mulVec_mulVec,hc,← mulVec_mulVec]
      have hf : ‖F s‖ ≤ 1 := by
        have he := Subsingleton.elim (inferInstance : DecidableEq I) (fun a b => Classical.propDecidable (a=b))
        have hn := h.pane.norm hs
        rw [← he] at hn
        exact hn
      have hb := Mesh.product_norm hf hf
      rw [one_mul] at hb
      exact (mv_le hb (row_euclidean ht hd (hR _ ht) v)).trans_eq (one_mul _)
    rw [← mulVec_mulVec]
    exact (h.low_windows.close (h.solution _) he (by positivity)).trans_eq (by ring)
  intro i
  let v := (dressing C W * (F s * F s)) i
  have hh : v ⬝ᵥ v ≤ 96*Real.sqrt dt*s^2*size v :=
    (le_abs_self _).trans ((Mesh.at_le _ i).trans (ha v))
  rw [dot_sq] at hh
  have hu : size v ≤ 96*Real.sqrt dt*s^2 := by
    by_contra! hn
    have hp : 0 < size v := lt_of_le_of_lt (by positivity) hn
    nlinarith only [hh,mul_lt_mul_of_pos_right hn hp]
  have hf := pow_le_pow_left₀ (nonneg _) hu 2
  rw [size_sq,mul_pow,mul_pow,Real.sq_sqrt hd.le] at hf
  exact hf.trans_eq (by ring)

end Reduction

end Kondo
