module

public import Kondo.ShellBand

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

theorem schur_plus {u v : ℝ} (ha : schur A ≤ u) (hb : schur B ≤ v) :
    schur (A+B) ≤ u+v := (schur_add _ _).trans (add_le_add ha hb)

theorem deriv_add (Z A B : Matrix I I ℝ) :
    Kondo.comm Z (A+B) = Kondo.comm Z A + Kondo.comm Z B := by
  simp only [comm,mul_add,add_mul]
  abel

theorem deriv_scale (Z A : Matrix I I ℝ) (r : ℝ) :
    Kondo.comm Z (r • A) = r • Kondo.comm Z A := by
  rw [comm,comm,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem deriv_one (Z : Matrix I I ℝ) : Kondo.comm Z 1 = 0 := by simp [comm]

theorem Frame.deriv (p : Frame Ω D H dt β) (hs : 0 < s) (Z : Matrix I I ℝ) :
    Kondo.comm Z (green Ω s) = -(green Ω s * Kondo.comm Z Ω * green Ω s) := by
  have he := p.inv hs
  have hh := congrArg (Kondo.comm Z) he
  rw [comm_right,deriv_one] at hh
  have h1 : Kondo.comm Z (mass Ω s) = Kondo.comm Z Ω := by
    rw [mass,deriv_add,deriv_scale,deriv_one,smul_zero,add_zero]
  have h2 := congrArg (fun B => B * green Ω s) hh
  simp only [add_mul,mul_assoc,mul_eq_one_comm.mp he,mul_one,zero_mul,h1] at h2
  rw [mul_assoc]
  exact eq_neg_of_add_eq_zero_left h2

/-- Commutators with a diagonal position observable. -/
structure Local (Ω D H Z : Matrix I I ℝ) (dt β : ℝ) : Prop extends Frame Ω D H dt β where
  symm : Ωᵀ = Ω
  normal : D*Dᵀ = Dᵀ*D
  fixed : Hᵀ = H
  time : ∀ {s : ℝ}, 0 < s → D * green Ω s = green Ω s * D
  zz : Zᵀ = Z
  lipD : schur (Kondo.comm Z D) ≤ 1
  lipH : schur (Kondo.comm Z H) ≤ 6

theorem Local.lipT (l : Local Ω D H Z dt β) : schur (Kondo.comm Z Dᵀ) ≤ 1 := by
  have h := l.lipD
  rw [← schur_sym,comm_trans,l.zz,comm_swap] at h
  simpa only [schur,transpose_neg,norm_neg] using h

theorem Local.rightD (l : Local Ω D H Z dt β) (hs : 0 < s) :
    schur (D*green Ω s) ≤ 12/s := by
  rw [← schur_sym,transpose_mul,green_sym l.symm]
  exact l.temp hs

theorem Local.rightH (l : Local Ω D H Z dt β) (hs : 0 < s) :
    schur (H*green Ω s) ≤ 36/s := by
  rw [← schur_sym,transpose_mul,l.fixed,green_sym l.symm]
  exact l.space hs

end Mesh

end Kondo
