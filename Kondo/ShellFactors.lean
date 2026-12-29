module

public import Kondo.ShellParse
public import Kondo.MeshRepresent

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

def screen (Ω : Matrix I I ℝ) (s : ℝ) := cut Ω s * cut Ω s
def halfShift (dt : ℝ) (C : Matrix I I ℝ) := C + (dt/2) • 1
def softBand (Ω C : Matrix I I ℝ) (s : ℝ) := screen Ω s * (screen Ω s * C)
def amp (s : ℝ) := s*Real.sqrt s

theorem amp_sq (hs : 0 < s) : amp s^2 = s^3 := by
  rw [amp,mul_pow,Real.sq_sqrt hs.le];ring

theorem screen_sym (hΩ : Ωᵀ = Ω) (s : ℝ) : (screen Ω s)ᵀ = screen Ω s := by
  rw [screen,transpose_mul,cut,transpose_smul,green_sym hΩ]

theorem half_product (A C : Matrix I I ℝ) (dt : ℝ) :
    A * halfShift dt C = A*C + (dt/2) • A := by
  rw [halfShift,mul_add,mul_smul_comm,mul_one]

omit [DecidableEq I]

theorem rows_shift (ha : Rows A a) (hb : Rows B b) (s : ℝ) :
    Rows (A+s • B) (2*a+2*s^2*b) := by
  intro i
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ha i) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hb i) (by positivity : 0 ≤ 2*s^2)))
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  linarith only [sq_nonneg (A i j-s*B i j)]

theorem shell_row (hd : 0 < dt) (hs : 0 < s) (ha : Rows A (36*dt*s^4)) (i : I) :
    size (fun j => A i j / Real.sqrt (dt*s)) ≤ 9*amp s := by
  apply le_of_sq_le_sq _ (by unfold amp;positivity)
  rw [size_sq,mul_pow,amp_sq hs]
  simp only [div_pow,Real.sq_sqrt (mul_pos hd hs).le,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  exact (ha i).trans (by linarith only [show 0 < dt*s^4 by positivity])

theorem shell_col (hd : 0 < dt) (hs : 0 < s) (hb : Rows Bᵀ (66*dt*s^2)) (j : I) :
    size (fun i => B i j * Real.sqrt (dt*s) / dt) ≤ 9*amp s := by
  apply le_of_sq_le_sq _ (by unfold amp;positivity)
  rw [size_sq,mul_pow,amp_sq hs]
  simp only [div_pow,mul_pow,Real.sq_sqrt (mul_pos hd hs).le,← Finset.sum_div,← Finset.sum_mul]
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (hb j) (mul_pos hd hs).le).trans
    (by linarith only [show 0 < dt^2*s^3 by positivity])

def shell_factors (hd : 0 < dt) (hs : 0 < s) (ha : Rows A (36*dt*s^4))
    (hb : Rows Bᵀ (66*dt*s^2)) : Wick.Factor I (raw dt (A * B)) (9*amp s) where
  row i j := A i j / Real.sqrt (dt*s)
  col j i := B i j * Real.sqrt (dt*s) / dt
  pos := by unfold amp; positivity
  eq i j := by
    have hp : 0 < Real.sqrt (dt*s) := by positivity
    rw [dotProduct,raw,Matrix.mul_apply,Finset.sum_div]
    exact sum_congr rfl fun k _ => by field_simp
  rows := shell_row hd hs ha
  cols := shell_col hd hs hb

end Mesh

end Kondo
