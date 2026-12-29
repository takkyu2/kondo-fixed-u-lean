module

public import Kondo.ShellSum
public import Kondo.MeshSlow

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

theorem layer_left (hd : 0 < dt) (hs : 0 < s) (he : e ≠ 0) :
    let p := s^2/(rho s e)^2
    p*p*(p*(6*dt*s^2/rho s e)) ≤ 6*dt*s^3*layer s e := by
  have hh := rho_pos hs e
  have hz := sq_pos_of_ne_zero he
  have h := mul_le_mul (pow_le_pow_left₀ hs.le (rho_ge e hs) 3)
    (pow_le_pow_left₀ (abs_nonneg _) (rho_abs e hs) 2) (sq_nonneg _) (by positivity)
  rw [sq_abs] at h
  dsimp only
  rw [layer,← rho_sq]
  field_simp
  rw [le_div_iff₀ hz]
  nlinarith only [h]

theorem layer_right (hd : 0 < dt) (hs : 0 < s) (he : e ≠ 0) :
    let p := s^2/(rho s e)^2
    p*(4/|e|)*(p*dt) ≤ 4*dt*s*layer s e := by
  have hh := rho_pos hs e
  have hz := abs_pos.mpr he
  have h := mul_le_mul (rho_ge e hs) (rho_abs e hs) hz.le hh.le
  dsimp only
  rw [layer,← rho_sq,← sq_abs e]
  field_simp
  nlinarith only [h]

theorem layer_pin (hs : 0 < s) (he : e ≠ 0) :
    s^2/(rho s e)^2 * (4/|e|) ≤ 4*s*weight e := by
  have hh := rho_pos hs e
  have hz := abs_pos.mpr he
  have h := mul_le_mul (rho_ge e hs) (rho_abs e hs) hz.le hh.le
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (e^2)⁻¹ ≤ weight e from le_add_of_nonneg_left zero_le_one) (by positivity : 0 ≤ 4*s))
  rw [← sq_abs e]
  field_simp
  nlinarith only [h]

theorem layer_smooth (n : ℕ) (hd : 0 < dt) (hs : 0 < s) (he : e ≠ 0) :
    Rows (smooth n dt s e * smooth n dt s e) (6*dt*s^3*layer s e) := by
  have hh := rho_pos hs e
  have hv := smooth_schur n dt e hs
  exact (square_both (schur_prod hv hv)
    (entry_mul hv (smooth_abs hd hs e) (by positivity)) (by positivity)
    (layer_left hd hs he)).1

theorem layer_filtered [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (he : e ≠ 0) (h : Near dt e) :
    let F := smooth n dt s e * filtered n dt T s e
    Rows F (4*dt*s*layer s e) ∧ Rows Fᵀ (4*dt*s*layer s e) := by
  have hh := rho_pos hs e
  have hv := smooth_schur n dt e hs
  have h₀ := smooth_le n dt e hs
  have h₁ := schur_prod hv (line_norm ht hd hn he h)
  have h₂ := entry_mul hv (line_abs ht hd hn e) hd.le
  have hv' := schur_prod h₀ h₁
  have ht' := entry_mul h₀ h₂ (by positivity)
  rw [one_mul] at hv'
  simp only [one_mul] at ht'
  exact square_both hv' ht' (by positivity) (layer_right hd hs he)

end Mesh

end Kondo
