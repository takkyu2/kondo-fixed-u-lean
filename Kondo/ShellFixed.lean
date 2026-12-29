module

public import Kondo.ShellPin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {m n : ℕ} {dt T s t r e a x : ℝ} {E : Levels (oneBody (cubeJ m))}

theorem smooth_pin (n : ℕ) (dt : ℝ) (hs : 0 < s) (he : e ≠ 0) :
    schur (smooth n dt s e) ≤ s^2 * weight e := by
  apply (smooth_schur _ _ _ hs).trans
  rw [div_eq_mul_inv,rho_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (show (e^2)⁻¹ ≤ weight e from le_add_of_nonneg_left zero_le_one)
  exact inv_anti₀ (sq_pos_of_ne_zero he) (le_add_of_nonneg_left (sq_nonneg _))

theorem screen_pin (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt : ℝ) (hs : 0 < s) :
    TimePin (screen (omega m n dt) s) (4*s^2) := by
  let A := screen (omega m n dt) s
  have he : Aᵀ = A := screen_sym (om_sym m n dt) s
  have hp (x : MeshBox m n) (y : Cube m) : (∑ i, |A x (i,y)|) ≤ 4*s^2 := by
    unfold A
    rw [screen,cut_eq E n dt hs,modal_mul]
    refine pin_bound E _ (sq_nonneg _) ?_ _ _ _
    intro k
    exact (schur_prod (smooth_le n dt (E.e k) hs) (smooth_pin n dt hs
      (no_zero E k))).trans_eq (by ring)
  intro x y
  have hh : (∑ i, |Aᵀ x (i,y)|) ≤ 4*s^2 := by rw [he];exact hp x y
  exact ⟨hp x y,hh⟩

theorem Detailed.soft_pin (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    TimePin (softBand (omega m n dt) (centered E n dt T) s) (18*s) := by
  let _ : NeZero n := ⟨q.npos.ne'⟩
  have h₀ : TimePin (low (omega m n dt) (actual E n dt T) s) (16*s) :=
    fun x y => layer_pinned q.temp q.step q.exact_dt hs q.near x.1 x.2 y
  have hh : TimePin (screen (omega m n dt) s * centered E n dt T) (18*s) := by
    rw [centered,half_product]
    rw [low,← mul_assoc] at h₀
    apply (h₀.shift (screen_pin E n dt hs) (half_pos q.step).le).mono
    linarith only [mul_le_mul_of_nonneg_right q.small (sq_nonneg s),
      mul_le_mul_of_nonneg_right hl hs.le]
  apply hh.pass (by positivity) ((physical m q.step q.exact_dt).screen_le hs)
  unfold centered
  rw [mul_assoc,screen_comm (actual_comm q.temp q.step q.exact_dt hs E)]

theorem Detailed.shell_pin (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1)
    (ht : 0 < t) (ht' : t ≤ s) :
    TimePin (highShell (omega m n dt) (centered E n dt T) s t) (36*s) := by
  let A := screen (omega m n dt) s
  let B := screen (omega m n dt) t
  let C := centered E n dt T
  have hp := (physical m q.step q.exact_dt).screen_le hs
  have h₁ : B*A = A*B := screen_comm (screen_comm ((om_peak m n dt).filters hs ht)).symm
  have h₂ : C*A = A*C := screen_comm (actual_comm q.temp q.step q.exact_dt hs E)
  have h₃ : softBand (omega m n dt) C t * A = A*softBand (omega m n dt) C t := by
    change B*(B*C)*A = A*(B*(B*C))
    rw [mul_assoc,mul_assoc,h₂,← mul_assoc B A,h₁,mul_assoc,← mul_assoc B A,h₁,mul_assoc]
  have h₄ : A*softBand (omega m n dt) C t*A = A*(A*softBand (omega m n dt) C t) := by
    rw [mul_assoc,h₃]
  have hv := (q.soft_pin ht (ht'.trans hl)).pass (by positivity) hp h₃
  have hx := hv.pass (by positivity) hp h₄
  have he := split_shell (actual_comm q.temp q.step q.exact_dt hs E) t
  unfold A C centered at h₄
  unfold centered
  rw [eq_sub_iff_add_eq.mpr he.symm,h₄]
  exact ((q.soft_pin hs hl).sub hx).mono (by linarith only [ht'])

end Mesh

end Kondo
