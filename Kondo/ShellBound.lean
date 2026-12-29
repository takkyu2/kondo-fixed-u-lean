module

public import Kondo.ShellFixed
public import Kondo.ShellUltraviolet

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

theorem Detailed.pin (q : Detailed E n dt T) :
    let C := centered E n dt T
    TimePin (C-softBand (omega m n dt) C 1) 67 := by
  let _ : NeZero n := ⟨q.npos.ne'⟩
  let F := actual E n dt T
  let L := low (omega m n dt) F 1
  have hl : TimePin L (16*1) :=
    fun x y => layer_pinned q.temp q.step q.exact_dt zero_lt_one q.near x.1 x.2 y
  have hd : TimePin (F-L) (4*8) :=
    fun x y => high_pinned q.temp q.step q.exact_dt zero_lt_one q.near x.1 x.2 y
  have hp : TimePin F 48 := by
    have hm : TimePin (-L) (16*1) := by
      intro x y
      simpa only [Matrix.neg_apply,abs_neg] using hl x y
    have he := hd.sub hm
    rw [sub_neg_eq_add,sub_add_cancel] at he
    norm_num at he
    exact he
  have hi : TimePin (1 : Matrix (MeshBox m n) (MeshBox m n) ℝ) 1 := by
    rintro ⟨i,x⟩ y
    by_cases h : x=y
    · subst y
      simp [Matrix.one_apply,apply_ite abs]
    simp [h,Ne.symm h]
  exact ((hp.shift hi (half_pos q.step).le).sub (q.soft_pin zero_lt_one le_rfl)).mono
    (by linarith only [q.small])

theorem Detailed.complete (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    let C := softBand (omega m n dt) (centered E n dt T) s
    Biframe dt C (9*amp s) ∧ schur C ≤ 8065*(1/T) ∧ TimePin C (18*s) := by
  let _ : NeZero n := ⟨q.npos.ne'⟩
  have p := physical m q.step q.exact_dt
  have ht := q.temp
  have he := p.full (q.fine (0,0)).toReady (by positivity)
  have hd : dt ≤ 1/T := by
    rw [← q.exact_dt]
    exact le_mul_of_one_le_left q.step.le (by exact_mod_cast q.npos)
  refine ⟨q.biframe hs hl,(p.soft_le hs _).trans ?_,q.soft_pin hs hl⟩
  unfold centered halfShift
  refine (schur_plus he (le_refl _)).trans ?_
  rw [schur_scale,abs_of_pos (half_pos q.step),schur_one]
  linarith only [hd,q.step]

theorem Detailed.slice (q : Detailed E n dt T) (hs : 0 < s) :
    let P := screen (omega m n dt) s
    Pᵀ = P ∧ schur P ≤ 1 ∧ schur (momentMatrix (meshDist dt) P) ≤ 912/s := by
  exact ⟨screen_sym (om_sym m n dt) s,(physical m q.step q.exact_dt).screen_le hs,
    deriv_dist (meshDist dt) (meshDist_diag dt) (meshDist_pos q.step) (meshDist_sym dt)
      (fun i => (physical_local q.step i).deriv_screen hs) (by positivity)⟩

end Mesh

end Kondo
