module

public import Kondo.ShellCommute
public import Kondo.ShellFactors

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

theorem Peak.cut_comm (p : Peak Ω D) (hs : 0 < s) (ha : A * Ω = Ω * A) :
    A * cut Ω s = cut Ω s * A := by
  rw [cut,smul_mul_assoc,mul_smul_comm,p.comm hs ha]

theorem Peak.filters (p : Peak Ω D) (hs : 0 < s) (ht : 0 < t) :
    cut Ω s * cut Ω t = cut Ω t * cut Ω s :=
  p.cut_comm ht (p.cut_comm hs (A := Ω) rfl).symm

theorem screen_comm (ha : A * cut Ω s = cut Ω s * A) :
    A * screen Ω s = screen Ω s * A := by
  rw [screen,← mul_assoc,ha,mul_assoc,ha,mul_assoc]

theorem Frame.screen_le (p : Frame Ω D H dt β) (hs : 0 < s) :
    schur (screen Ω s) ≤ 1 := (schur_prod (p.cut_le hs) (p.cut_le hs)).trans (by norm_num)

theorem Frame.soft_le (p : Frame Ω D H dt β) (hs : 0 < s) (C : Matrix I I ℝ) :
    schur (softBand Ω C s) ≤ schur C :=
  (schur_prod (p.screen_le hs) (schur_prod (p.screen_le hs) le_rfl)).trans_eq (by ring)

theorem Frame.four_le (p : Frame Ω D H dt β) (h : Ready D H C dt) (hs : 0 < s) :
    schur (C - softBand Ω C s) ≤ 672/s := by
  have he := p.high_le h hs
  rw [low,← mul_assoc] at he
  have hh : C - softBand Ω C s =
      C - screen Ω s * C + screen Ω s * (C - screen Ω s * C) := by
    rw [softBand,mul_sub];abel
  rw [hh]
  exact (schur_add _ _).trans ((add_le_add he
    (schur_prod (p.screen_le hs) he)).trans_eq (by ring))

theorem shift_budget (hd : 0 < dt) (hd' : dt ≤ 1) (hs : 0 < s) (hs' : s ≤ 1) :
    2*(24*dt*s^2)+2*(dt/2)^2*(36*dt*s^4) ≤ 66*dt*s^2 := by
  have hp := pow_le_pow_left₀ (mul_pos hd hs).le
    (show dt*s ≤ 1 from (mul_le_of_le_one_left hs.le hd').trans hs') 2
  linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ dt*s^2)]

variable {m n : ℕ} {T : ℝ} {E : Levels (oneBody (cubeJ m))}

theorem actual_comm (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (hs : 0 < s)
    (E : Levels (oneBody (cubeJ m))) :
    halfShift dt (actual E n dt T) * cut (omega m n dt) s =
      cut (omega m n dt) s * halfShift dt (actual E n dt T) := by
  rw [halfShift,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    actual_filter ht hd hn hs]

theorem shell_gram [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (h : ∀ k, Near dt (E.e k)) (hd' : dt ≤ 1) (hs' : s ≤ 1) :
    Nonempty (Wick.Factor (Fin n × Cube m)
      (raw dt (softBand (omega m n dt) (halfShift dt (actual E n dt T)) s)) (9*amp s)) := by
  have hp := layer_cut E n hd hs
  have he := (layer_low ht hd hn hs h).2
  rw [low,← mul_assoc] at he
  refine ⟨shell_factors hd hs hp ?_⟩
  rw [half_product,transpose_add,transpose_smul,screen_sym (om_sym m n dt)]
  exact fun i => (rows_shift he hp (dt/2) i).trans (shift_budget hd hd' hs hs')

end Mesh

end Kondo
