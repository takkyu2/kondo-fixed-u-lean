module

public import Kondo.TerminalTail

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
  {C A B U H D Ω : Matrix I I ℝ}
  {b dt a s t : ℝ}

theorem window_soft [Nonempty I] (p : Mesh.Frame Ω D H dt b)
    (h : Ready D H C dt) (hp : Peak Ω D) (hd : 0 < dt) (hu : dt ≤ 1)
    (hs : 0 < s) (hl : s ≤ 1) (ht : 0 < t) :
    schur ((1-Mesh.cut Ω t)*softBand Ω (halfShift dt C) s) ≤ 2^14/t := by
  have hi := p.screen_le hs
  have hv : schur ((1-Mesh.cut Ω t)*screen Ω s) ≤ 2/t := by
    rw [screen,← mul_assoc]
    exact (schur_prod (window_layer p ht hs hl) (p.cut_le hs)).trans_eq (mul_one _)
  have hc : (1-Mesh.cut Ω t)*screen Ω s = screen Ω s*(1-Mesh.cut Ω t) := by
    rw [sub_mul,one_mul,mul_sub,mul_one,screen_comm (hp.filters ht hs)]
  have hb : schur ((1-Mesh.cut Ω t)*C) ≤ 168/t := by
    rw [window_eq p ht,mul_assoc]
    exact p.bulk h ht
  rw [softBand,half_product,mul_add,mul_smul_comm,mul_add,mul_smul_comm,← mul_assoc,
    hc,mul_assoc,← mul_assoc _ (screen Ω s) C,hc,mul_assoc]
  have h₁ := schur_prod hi (schur_prod hi hb)
  refine (schur_add ..).trans ((add_le_add (d:=dt/2*(2/t*1)) h₁ ?_).trans ?_)
  · rw [schur_scale,abs_of_pos (half_pos hd),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (schur_prod hv hi) (half_pos hd).le
  field_simp
  linarith only [hu]

theorem window_comm (hp : Peak Ω D) (hs : 0 < s) (ht : 0 < t)
    (he : C * Mesh.cut Ω t = Mesh.cut Ω t * C) :
    softBand Ω C s * Mesh.cut Ω t = Mesh.cut Ω t * softBand Ω C s := by
  rw [softBand,mul_assoc,mul_assoc,he,← mul_assoc (Mesh.cut _ _),
    screen_comm (hp.filters ht hs),mul_assoc,← mul_assoc (Mesh.cut _ _),
    screen_comm (hp.filters ht hs),mul_assoc]

theorem window_smooth (p : Mesh.Frame Ω D H dt b) (ht : 0 < t) :
    schur (Mesh.cut Ω t) ≤ 12*b*t := by
  rw [Mesh.cut,schur_scale,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (p.gap ht) (sq_nonneg _)).trans_eq (by field_simp)

end Reduction

end Kondo
