module

public import Kondo.TerminalWindow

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


def WindowBound (F : ℝ → Matrix I I ℝ) (b M : ℝ) (x : I → ℝ) :=
  ‖x‖ ≤ M*b/2 ∧ ∀ t, 0 < t → ‖F t *ᵥ x‖ ≤ M*t

theorem Windows.adjust (h : Windows F H b) (hM : 0 ≤ M)
    (hx : ‖x‖ ≤ M*b/2) (hz : ∀ t, 0 < t → t ≤ b → ‖F t *ᵥ x‖ ≤ M*t) :
    WindowBound F b M x := by
  refine ⟨hx, fun t ht => ?_⟩
  rcases le_total t b with hd|hd
  · exact hz _ ht hd
  exact (mv_le (h.bound _ ht) hx).trans (by linarith only [mul_le_mul_of_nonneg_left hd hM])

theorem Windows.whole (h : Windows F H b) (he : x = y + H *ᵥ x)
    (hy : WindowBound F b a y) (hx : WindowBound F b M x) (ha : 0 ≤ a) (hm : 32*a ≤ M) :
    ‖x‖ ≤ M/2*b/2 := by
  have hb := h.pos
  conv_lhs => rw [window_identity he (h.commute (b/64) (by positivity))]
  have hn := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hy.1 (show ‖F (b/64) *ᵥ (x-y)‖ ≤ M*(b/64)+a*(b/64) by
      rw [mulVec_sub]
      exact (norm_sub_le ..).trans (add_le_add (hx.2 _ (by positivity)) (hy.2 _ (by positivity))))))
      (mv_le h.last hx.1))
  exact hn.trans (by linarith only [mul_le_mul_of_nonneg_right hm hb.le,mul_nonneg ha hb.le])

theorem Windows.local_bound (h : Windows F H b) (he : x = y + H *ᵥ x)
    (hy : WindowBound F b a y) (hx : WindowBound F b M x) (ha : 0 ≤ a) (hm : 32*a ≤ M)
    (ht : 0 < t) (hb : t ≤ b) :
    ‖(F t * F (4*t)) *ᵥ x‖ ≤ M*t/4 := by
  have hc : 0 < 4*t := by positivity
  have hd : 0 < t/64 := by positivity
  have h1 : ‖(F t * F (4*t)) *ᵥ y‖ ≤ 2*(a*t) := by
    rw [h.mutual_comm _ _ ht hc,← mulVec_mulVec]
    exact mv_le (h.bound _ hc) (hy.2 _ ht)
  have h2 : ‖F (t/64) *ᵥ (x-y)‖ ≤ M*(t/64)+a*(t/64) := by
    rw [mulVec_sub]
    exact (norm_sub_le ..).trans (add_le_add (hx.2 _ hd) (hy.2 _ hd))
  rw [window_product he (h.commute _ hd) (h.commute _ hc) (h.mutual_comm _ _ hc hd)]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add h1
    (mv_le (Mesh.product_norm (h.bound _ ht) (h.bound _ hc)) h2)))
    (mv_le (h.middle _ ht hb) (hx.2 _ hc))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hm ht.le,mul_nonneg ha ht.le]

end Reduction

end Kondo
