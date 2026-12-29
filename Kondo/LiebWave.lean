module

public import Kondo.LiebChart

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

theorem re_mul (t : ℝ) (X Y : Op V) :
    waveRe L t (X*Y) =
      waveRe L t X * waveRe L t Y - waveIm L t X * waveIm L t Y := by
  apply Slab.rep_inj L
  ext i j
  simp only [waveRe,waveIm,map_sub,L.rep_mul,Matrix.sub_apply,paint_entry,
    Matrix.mul_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [show t*(L.e i-L.e j) = t*(L.e i-L.e k)+t*(L.e k-L.e j) by ring,Real.cos_add]
  ring

theorem im_mul (t : ℝ) (X Y : Op V) :
    waveIm L t (X*Y) =
      waveIm L t X * waveRe L t Y + waveRe L t X * waveIm L t Y := by
  apply Slab.rep_inj L
  ext i j
  simp only [waveRe,waveIm,map_add,L.rep_mul,Matrix.add_apply,paint_entry,
    Matrix.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [show t*(L.e i-L.e j) = t*(L.e i-L.e k)+t*(L.e k-L.e j) by ring,Real.sin_add]
  ring

def phase (f : ℝ → ℝ) (t : ℝ) :=
  back L (diagonal fun i => f (t * L.e i))

theorem phase_cap {f : ℝ → ℝ} (h : ∀ r, |f r| ≤ 1) (t : ℝ) :
    Cap (phase L f t) 1 := by
  have hd : Cap (diagonal fun i => f (t * L.e i)) 1 := by
    refine ⟨zero_le_one,fun y => ?_⟩
    rw [one_mul]
    apply contract
    intro i
    rw [mulVec_diagonal,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h _)
  have hu := Cap.ortho L.left
  exact ((hu.mul hd).mul (transpose hu)).mono (by norm_num)

theorem re_eq (t : ℝ) (X : Op V) :
    waveRe L t X = phase L Real.cos t * X * phase L Real.cos t +
      phase L Real.sin t * X * phase L Real.sin t := by
  apply Slab.rep_inj L
  ext i j
  simp only [waveRe,map_add,L.rep_mul,Matrix.add_apply,paint_entry,phase,rep_back,
    mul_diagonal,diagonal_mul,mul_sub,Real.cos_sub]
  ring

theorem im_eq (t : ℝ) (X : Op V) :
    waveIm L t X = phase L Real.sin t * X * phase L Real.cos t -
      phase L Real.cos t * X * phase L Real.sin t := by
  apply Slab.rep_inj L
  ext i j
  simp only [waveIm,map_sub,L.rep_mul,Matrix.sub_apply,paint_entry,phase,rep_back,
    mul_diagonal,diagonal_mul,mul_sub,Real.sin_sub]
  ring

theorem wave_cap (t : ℝ) (hx : Cap X a) :
    Cap (waveRe L t X) (2*a) ∧ Cap (waveIm L t X) (2*a) := by
  have hc := phase_cap L Real.abs_cos_le_one t
  have hs := phase_cap L Real.abs_sin_le_one t
  rw [re_eq,im_eq]
  exact ⟨(((hc.mul hx).mul hc).add ((hs.mul hx).mul hs)).mono (by linarith),
    (((hs.mul hx).mul hc).sub ((hc.mul hx).mul hs)).mono (by linarith)⟩

end Lieb

end Kondo
