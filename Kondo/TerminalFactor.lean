module

public import Kondo.TerminalVectors

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I : Type} [Fintype I] [DecidableEq I]
  {F : ℝ → Matrix I I ℝ} {C W H A B : Matrix I I ℝ}
  {x y : I → ℝ} {a c s t b l M dt δ : ℝ}

def finalFactor (hd : 0 < dt) (hs : 0 < s) (ha : Mesh.Rows A (96^2*dt*s^4))
    (hb : Mesh.Rows Bᵀ (66*dt*s^2)) : Wick.Factor I (raw dt (A * B)) (32*amp s) where
  row i j := A i j / Real.sqrt (dt*s) / 3
  col j i := B i j * Real.sqrt (dt*s) / dt * 3
  pos := by unfold amp; positivity
  eq i j := by
    have hp : 0 < Real.sqrt (dt*s) := by positivity
    rw [dotProduct,raw,Matrix.mul_apply,Finset.sum_div]
    exact sum_congr rfl fun k _ => by field_simp
  rows i := by
    apply le_of_sq_le_sq _ (by unfold amp; positivity)
    rw [size_sq,mul_pow,amp_sq hs]
    simp only [div_pow,Real.sq_sqrt (mul_pos hd hs).le,← Finset.sum_div]
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    exact (ha i).trans (by linarith only [show 0 < dt*s^4 by positivity])
  cols j := by
    apply le_of_sq_le_sq _ (by unfold amp; positivity)
    rw [size_sq,mul_pow,amp_sq hs]
    simp only [div_pow,mul_pow,Real.sq_sqrt (mul_pos hd hs).le,← Finset.sum_mul,← Finset.sum_div]
    rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 3^2),div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (hb j) (mul_pos hd hs).le).trans
      (by linarith only [show 0 < dt^2*s^3 by positivity])

def asym (D : I → I → ℝ) (i j : I) := (D i j - D j i)/2

omit [Fintype I] [DecidableEq I] in
theorem asym_skew (D : I → I → ℝ) (i j : I) : asym D j i = -asym D i j := by
  unfold asym; ring

omit [Fintype I] [DecidableEq I] in
theorem asym_gauss {V : Type} [Fintype V] {D : I → I → ℝ} (u : Wick.Factor V D a) :
    Noise.Gaussian (asym D) (a+a+(a+a)) := by
  have half (v : V → ℝ) (hv : size v ≤ a) : size ((1/2:ℝ) • v) ≤ a := by
    refine le_trans (contract _ v ?_) hv
    intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
  apply Noise.gram_gaussian (D:=V ⊕ V)
  refine ⟨fun i => Sum.elim (u.row i) (u.col i),fun j =>
    Sum.elim ((1/2:ℝ) • u.col j) ((-1/2:ℝ) • u.row j),
    add_nonneg u.pos u.pos,asym_skew _,?_,fun i => Noise.join_le (u.rows i) (u.cols i),?_⟩
  · intro x y
    rw [dotProduct_comm,asym,← u.eq,← u.eq]
    simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,
      smul_eq_mul,mul_left_comm (u.row x _) (1/2:ℝ),mul_left_comm (u.col x _) (-1/2:ℝ),
      ← Finset.mul_sum,mul_comm (u.col x _) (u.row y _)]
    ring
  intro j
  refine Noise.join_le (half _ (u.cols j)) ?_
  simpa [size,neg_div] using half _ (u.rows j)

end Reduction

end Kondo
