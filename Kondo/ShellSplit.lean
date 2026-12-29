module

public import Kondo.ShellLipschitz

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D H C A B Z : Matrix I I ℝ}
  {s t dt β a b : ℝ}

theorem double_high {u v w : ℝ} (hp : schur A ≤ 1) (hq : schur (comm Z A) ≤ w)
    (ha : schur (C-A*C) ≤ u) (hb : schur (comm Z (C-A*C)) ≤ v) :
    schur (C-A*(A*C)) ≤ u+u ∧ schur (comm Z (C-A*(A*C))) ≤ v+(w*u+1*v) := by
  have he : C-A*(A*C) = (C-A*C) + A*(C-A*C) := by rw [mul_sub];abel
  rw [he,deriv_add]
  exact ⟨(schur_plus ha (schur_prod hp ha)).trans_eq (by ring),
    schur_plus hb (deriv_pair hp ha hq hb)⟩

theorem Local.window [Nonempty I] (l : Local Ω D H Z dt β)
    (h : Close D H C Z dt) (hd : 0 < dt) (hd' : dt ≤ 1) (hs : 0 < s) (hl : s ≤ 1) :
    let A := halfShift dt C - softBand Ω (halfShift dt C) s
    schur A ≤ 676/s ∧ schur (comm Z A) ≤ 2^20/s^3 := by
  obtain ⟨hu,hv⟩ := l.bulk_half h hd hd' hs hl
  obtain ⟨hu,hv⟩ := double_high (l.cut_le hs) (l.deriv_cut hs) hu hv
  rw [← mul_assoc] at hu hv
  obtain ⟨hu,hv⟩ := double_high (l.screen_le hs) (l.deriv_screen hs) hu hv
  exact ⟨hu.trans_eq (by ring),hv.trans (by field_simp;linarith only [hl])⟩

/-- The high shell after one smoothed substitution. -/
def highShell (Ω C : Matrix I I ℝ) (s t : ℝ) :=
  screen Ω s * ((C - softBand Ω C t) * screen Ω s)

theorem split_shell (hs : A * cut Ω s = cut Ω s * A) (t : ℝ) :
    softBand Ω A s = highShell Ω A s t + screen Ω s * softBand Ω A t * screen Ω s := by
  unfold highShell softBand
  rw [mul_assoc (screen Ω s) (screen Ω t * _),← mul_add,← add_mul,
    sub_add_cancel,screen_comm hs]

theorem Local.shell [Nonempty I] (l : Local Ω D H Z dt β)
    (h : Close D H C Z dt) (hd : 0 < dt) (hd' : dt ≤ 1) (hs : 0 < s)
    (hl : s ≤ 1) (ht : 0 < t) (ht' : t ≤ s) :
    let A := highShell Ω (halfShift dt C) s t
    schur A ≤ 676/t ∧ schur (comm Z A) ≤ 2^22/t^3 := by
  obtain ⟨hu,hv⟩ := l.window h hd hd' ht (ht'.trans hl)
  have hp := l.screen_le hs
  have hq := (l.deriv_screen hs).trans
    (div_le_div_of_nonneg_left (by norm_num) ht ht')
  refine ⟨(schur_prod hp (schur_prod hu hp)).trans_eq (by ring),
    (deriv_pair hp (schur_prod hu hp) hq (deriv_pair hu hp hv hq)).trans ?_⟩
  field_simp
  linarith only [ht'.trans hl]

end Mesh

end Kondo
