module

public import Kondo.LiebSmooth

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Lieb

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y : Op V} {g u T a b t p q d : ℝ}

variable (L : Levels A)

theorem double_re (t s : ℝ) (X : Op V) :
    (2:ℝ) • waveRe L t (waveRe L s X) = waveRe L (t+s) X + waveRe L (t-s) X := by
  apply Slab.rep_inj L
  ext i j
  simp only [waveRe,map_smul,Matrix.smul_apply,smul_eq_mul,map_add,Matrix.add_apply,
    paint_entry,add_mul t s,sub_mul t s,Real.cos_add,Real.cos_sub]
  ring

theorem double_im (t s : ℝ) (X : Op V) :
    (2:ℝ) • waveIm L t (waveIm L s X) = waveRe L (t-s) X - waveRe L (t+s) X := by
  apply Slab.rep_inj L
  ext i j
  simp only [waveRe,waveIm,map_smul,Matrix.smul_apply,smul_eq_mul,map_sub,Matrix.sub_apply,
    paint_entry,add_mul t s,sub_mul t s,Real.cos_add,Real.cos_sub]
  ring

theorem double_mix (t s : ℝ) (X : Op V) :
    (2:ℝ) • waveIm L t (waveRe L s X) = waveIm L (t+s) X + waveIm L (t-s) X := by
  apply Slab.rep_inj L
  ext i j
  simp only [waveRe,waveIm,map_smul,Matrix.smul_apply,smul_eq_mul,map_add,Matrix.add_apply,
    paint_entry,add_mul t s,sub_mul t s,Real.sin_add,Real.sin_sub]
  ring

theorem commute (t s : ℝ) (X : Op V) :
    waveRe L t (waveIm L s X) = waveIm L s (waveRe L t X) := by
  apply Slab.rep_inj L
  ext i j
  simp only [waveRe,waveIm,paint_entry]
  ring

theorem recover (t : ℝ) (X : Op V) :
    waveRe L t (waveRe L t X) + waveIm L t (waveIm L t X) = X := by
  apply Slab.rep_inj L
  ext i j
  simp only [waveRe,waveIm,map_add,Matrix.add_apply,paint_entry,← mul_assoc,← sq,
    ← add_mul,Real.cos_sq_add_sin_sq,one_mul]

end Lieb

end Kondo
