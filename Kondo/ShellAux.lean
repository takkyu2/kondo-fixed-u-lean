module

public import Kondo.ShellVector
public import Kondo.ShellMoment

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

theorem Detailed.biframe (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    Biframe dt (softBand (omega m n dt) (centered E n dt T) s) (9*amp s) := by
  let _ : NeZero n := ⟨q.npos.ne'⟩
  exact ⟨_,_,shell_gram q.temp q.step q.exact_dt hs q.near q.small hl⟩

theorem amp_mono (ht : 0 < t) (ht' : t ≤ s) : amp t ≤ amp s :=
  mul_le_mul ht' (Real.sqrt_le_sqrt ht') (Real.sqrt_nonneg _) (ht.trans_le ht').le

theorem Detailed.aux (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1)
    (ht : 0 < t) (ht' : t ≤ s) :
    Biframe dt (highShell (omega m n dt) (centered E n dt T) s t) (18*amp s) := by
  have p := (physical m q.step q.exact_dt).screen_le hs
  have hx := (q.biframe ht (ht'.trans hl)).push p p
  have he := split_shell (actual_comm q.temp q.step q.exact_dt hs E) t
  unfold centered
  rw [eq_sub_iff_add_eq.mpr he.symm]
  apply ((q.biframe hs hl).sub hx).mono
  linarith only [amp_mono ht ht']

theorem Biframe.gaussian {I : Type} {A : Matrix I I ℝ} {b : ℝ}
    (h : Biframe dt A b) : Noise.Gaussian (Gas.kernel (raw dt A)) (b+b) := by
  obtain ⟨V,inst,⟨v⟩⟩ := h
  exact Noise.gram_gaussian (Gas.liftSpin v).gram

theorem Detailed.gaussian (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1)
    (ht : 0 < t) (ht' : t ≤ s) :
    Noise.Gaussian (Gas.kernel (raw dt (highShell (omega m n dt)
      (centered E n dt T) s t))) (36*amp s) := by
  rw [show 36*amp s = 18*amp s+18*amp s by ring]
  exact (q.aux hs hl ht ht').gaussian

end Mesh

end Kondo
