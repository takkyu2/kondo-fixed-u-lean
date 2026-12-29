module

public import Kondo.ShellLocal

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

theorem Local.opened (l : Local Ω D H Z dt β) (s : ℝ) (A : Matrix I I ℝ) :
    green Ω s * comm Z Ω * A =
      green Ω s * comm Z Dᵀ * (D*A) +
      green Ω s * Dᵀ * comm Z D * A +
      (green Ω s * comm Z H * (H*A) + green Ω s * H * comm Z H * A) := by
  rw [congrArg (comm Z) l.sum,deriv_add,comm_right,comm_right]
  simp only [mul_add,add_mul,mul_assoc]

theorem Local.resolvent (l : Local Ω D H Z dt β) (hs : 0 < s) :
    schur (comm Z (green Ω s)) ≤ 456/s^3 := by
  rw [l.toFrame.deriv hs,show ∀ A : Matrix I I ℝ, schur (-A) = schur A from
    fun _ => by simp [schur],l.opened]
  have hh := l.soft hs
  exact (schur_plus (schur_plus
    (schur_prod (schur_prod hh l.lipT) (l.rightD hs))
    (schur_prod (schur_prod (l.temp hs) l.lipD) hh))
    (schur_plus
      (schur_prod (schur_prod hh l.lipH) (l.rightH hs))
      (schur_prod (schur_prod (l.space hs) l.lipH) hh))).trans_eq (by ring)

theorem Local.two [Nonempty I] (l : Local Ω D H Z dt β) (hs : 0 < s) (hl : s ≤ 1) :
    schur (D*(green Ω s*Dᵀ)) ≤ 218/s := by
  have he := l.inv hs
  rw [mass,mul_add,mul_smul_comm,mul_one] at he
  have hm : D*(green Ω s*Dᵀ) = (1-cut Ω s)-green Ω s * H * H := by
    rw [← mul_assoc,l.time hs,mul_assoc,l.normal,eq_sub_iff_add_eq,mul_assoc,← mul_add,
      ← l.sum,cut,eq_sub_iff_add_eq]
    exact he
  rw [hm]
  have ha : schur (1 : Matrix I I ℝ) ≤ 1 := by
    exact schur_one.le
  have hb := (schur_sub (1 : Matrix I I ℝ) (cut Ω s)).trans (add_le_add ha (l.cut_le hs))
  refine (schur_sub _ _).trans ((add_le_add hb (schur_prod (l.space hs) l.hop)).trans ?_)
  field_simp
  linarith only [hl]

end Mesh

end Kondo
