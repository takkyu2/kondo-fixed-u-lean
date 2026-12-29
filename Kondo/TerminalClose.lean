module

public import Kondo.TerminalImprove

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


theorem Windows.improve (h : Windows F H b) (he : x = y + H *ᵥ x)
    (hy : WindowBound F b a y) (hx : WindowBound F b M x) (ha : 0 ≤ a) (hm : 32*a ≤ M) :
    WindowBound F b (M/2) x := by
  have hM : 0 ≤ M := by linarith
  apply h.adjust (by positivity) (h.whole he hy hx ha hm)
  intro t ht hb
  rw [h.shift _ ht,add_mulVec,smul_mulVec,smul_mulVec]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/16),abs_of_pos (by norm_num : (0:ℝ) < 15/16)]
  linarith only [h.local_bound he hy hx ha hm ht hb,hx.2 (4*t) (by positivity),
    mul_nonneg hM ht.le]

omit [DecidableEq I] in
theorem WindowBound.mono (h : WindowBound F b M x) (hb : 0 < b) (hc : M ≤ c) :
    WindowBound F b c x :=
  ⟨h.1.trans (by linarith only [mul_le_mul_of_nonneg_right hc hb.le]),
    fun t ht => (h.2 t ht).trans (mul_le_mul_of_nonneg_right hc ht.le)⟩

theorem Windows.rough (h : Windows F H b) (x : I → ℝ) :
    ∃ M, 0 ≤ M ∧ WindowBound F b M x := by
  have hb := h.pos
  obtain ⟨c,hc,hf⟩ := h.start
  refine ⟨max (2*‖x‖/b) (c*‖x‖),by positivity,h.adjust (by positivity) ?_ ?_⟩
  · have hu := (div_le_iff₀ hb).mp (le_max_left (2*‖x‖/b) (c*‖x‖))
    linarith only [hu]
  intro t ht hl
  exact (mv_le (hf t ht hl) le_rfl).trans (by
    linarith only [mul_le_mul_of_nonneg_right (le_max_right (2*‖x‖/b) (c*‖x‖)) ht.le])

theorem Windows.close (h : Windows F H b) (he : x = y + H *ᵥ x)
    (hy : WindowBound F b a y) (ha : 0 ≤ a) : ‖x‖ ≤ 2*a*b := by
  obtain ⟨c,hc,hx⟩ := h.rough x
  let r (n : ℕ) := c*((1:ℝ)/2)^n
  have hr (n : ℕ) : 0 ≤ r n := by unfold r; positivity
  have hR (n : ℕ) : WindowBound F b (32*a+r n) x := by
    induction n with
    | zero => exact hx.mono h.pos (by simp [r,ha])
    | succ n ih =>
      have hi := h.improve he hy ih ha (le_add_of_nonneg_right (hr _))
      refine hi.mono h.pos ?_
      rw [show r (n+1) = r n/2 by unfold r;rw [pow_succ];ring]
      linarith only [ha]
  have ht : Tendsto r atTop (𝓝 (0:ℝ)) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul c
  -- Apply the last window once more, now retaining the size of y.
  have hb := h.pos
  have hp : 0 < b/64 := by positivity
  have hf : ‖F (b/64) *ᵥ x‖ ≤ (32*a)* (b/64) := by
    simpa only [add_zero] using ge_of_tendsto
      ((ht.const_add (32*a)).mul_const (b/64)) (Eventually.of_forall fun n => (hR n).2 _ hp)
  have hh : ‖F (b/64) *ᵥ (x-y)‖ ≤ 32*a*(b/64) + a*(b/64) := by
    rw [mulVec_sub]
    exact (norm_sub_le ..).trans (add_le_add hf (hy.2 _ hp))
  have hd := mv_le h.last (le_refl ‖x‖)
  have hx' := ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hy.1 hh)) hd))
  rw [← window_identity he (h.commute _ hp)] at hx'
  linarith only [hx',mul_nonneg ha hb.le]

end Reduction

end Kondo
