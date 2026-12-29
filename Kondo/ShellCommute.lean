module

public import Kondo.MeshCombined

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

theorem turn_commute (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (e : ℝ) :
    turn n * line n dt T e = line n dt T e * turn n := by
  let q := decay dt e
  have hq : 0 < q := Real.exp_pos _
  let W := turn n - q • 1
  have hw : W * line n dt T e = (dt*q) • 1 := by
    rw [show W = turn n - q • 1 from rfl,sub_mul,smul_mul_assoc,one_mul,turn_line ht hn]
    unfold q
    abel
  have hr : W * ((dt*q)⁻¹ • line n dt T e) = 1 := by
    rw [mul_smul_comm,hw,inv_smul_smul₀ (by positivity)]
  have he := congrArg ((dt*q) • ·) (mul_eq_one_comm.mp hr)
  rw [smul_mul_assoc,smul_smul] at he
  unfold W at he
  rw [mul_inv_cancel₀ (by positivity),one_smul,mul_sub,mul_smul_comm,mul_one] at he
  rw [turn_line ht hn,sub_eq_iff_eq_add.mp he,add_comm]

theorem line_commute (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (e : ℝ) :
    line n dt T e * lap n dt = lap n dt * line n dt T e := by
  have hu := turn_commute ht hd hn e
  have he := congrArg (fun M => (turn n)ᵀ * M * (turn n)ᵀ) hu
  simp only [← mul_assoc,turn_left,one_mul] at he
  rw [mul_assoc,turn_right,mul_one] at he
  simp only [lap_form,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_sub,
    sub_mul,mul_one,one_mul,hu,he]

theorem smooth_commute (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (e : ℝ) :
    line n dt T e * smooth n dt s e = smooth n dt s e * line n dt T e := by
  rw [smooth,mul_smul_comm,smul_mul_assoc,
    (lap_peak n dt).comm (rho_pos hs e) (line_commute ht hd hn e)]

theorem actual_filter (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (E : Levels (oneBody (cubeJ m))) :
    actual E n dt T * cut (omega m n dt) s = cut (omega m n dt) s * actual E n dt T := by
  rw [cut_eq E n dt hs,actual,modal_mul,modal_mul]
  simp only [smooth_commute ht hd hn hs]

end Mesh

end Kondo
