module

public import Kondo.ShellVariation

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

theorem Local.deriv_time [Nonempty I] (l : Local Ω D H Z dt β)
    (hs : 0 < s) (hl : s ≤ 1) :
    schur (comm Z (green Ω s * Dᵀ)) ≤ 3400/s^3 := by
  rw [comm_right,l.toFrame.deriv hs,neg_mul,mul_assoc _ (green Ω s) Dᵀ,l.opened]
  have hg := l.soft hs
  have ha := l.temp hs
  have hh := schur_plus (schur_plus
    (schur_prod (schur_prod hg l.lipT) (l.two hs hl))
    (schur_prod (schur_prod ha l.lipD) ha))
    (schur_plus
      (schur_prod (schur_prod hg l.lipH) (schur_prod l.hop ha))
      (schur_prod (schur_prod (l.space hs) l.lipH) ha))
  rw [show ∀ A : Matrix I I ℝ, -A = (-1:ℝ) • A from fun _ => (neg_one_smul ℝ _).symm]
  refine (schur_add _ _).trans ?_
  rw [schur_scale,abs_neg,abs_one,one_mul]
  refine (add_le_add hh (schur_prod hg l.lipT)).trans ?_
  field_simp
  linarith only [hl]

theorem Local.deriv_space (l : Local Ω D H Z dt β) (hs : 0 < s) (hl : s ≤ 1) :
    schur (comm Z (green Ω s * H)) ≤ 2750/s^3 := by
  rw [comm_right]
  refine (schur_plus (schur_prod (l.resolvent hs) l.hop)
    (schur_prod (l.soft hs) l.lipH)).trans ?_
  field_simp
  linarith only [hl]

theorem Local.deriv_cut (l : Local Ω D H Z dt β) (hs : 0 < s) :
    schur (comm Z (cut Ω s)) ≤ 456/s := by
  rw [cut,deriv_scale,schur_scale,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (l.resolvent hs) (sq_nonneg _)).trans_eq
    (by field_simp)

theorem Local.deriv_screen (l : Local Ω D H Z dt β) (hs : 0 < s) :
    schur (comm Z (screen Ω s)) ≤ 912/s := by
  rw [screen,comm_right]
  exact (schur_plus (schur_prod (l.deriv_cut hs) (l.cut_le hs))
    (schur_prod (l.cut_le hs) (l.deriv_cut hs))).trans_eq (by ring)

end Mesh

end Kondo
