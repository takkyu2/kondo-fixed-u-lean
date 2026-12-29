module

public import Kondo.MeshInverse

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

/-- Difference between the zero-mass pole and a regularized pole. -/
def layer (s e : ℝ) := s^2/(e^2*(s^2+e^2))

theorem layer_eq (s : ℝ) (he : e ≠ 0) :
    layer s e = (e^2)⁻¹ - (s^2+e^2)⁻¹ := by
  have hh := sq_pos_of_ne_zero he
  unfold layer
  field_simp
  ring

def shellRate (x : ℝ) (j : ℕ) := 2*x^2/(((j:ℝ)+1)^2*(x+j+1)^2)

theorem shell_step (hx : 0 < x) (n : ℕ) :
    (3*(n:ℝ)^2 + 3*n + 1)*shellRate x n ≤
      6*x^2*(1/(x+n) - 1/(x+n+1)) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  unfold shellRate
  rw [show 1/(x+n) - 1/(x+n+1) = 1/((x+n)*(x+n+1)) by field_simp;ring]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 3*(n:ℝ)^2 + 3*n + 1 ≤ 3*((n:ℝ)+1)^2 := by linarith only [hn]
  have h2 := mul_le_mul h1 (show x+n ≤ x+n+1 by linarith) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2*x^2*(x+n+1) by positivity)]

theorem shell_total (hx : 0 < x) (n : ℕ) :
    radial n (shellRate x) ≤ 6*x := by
  suffices h : radial n (shellRate x) ≤ 6*x-6*x^2*(1/(x+n)) from
    h.trans (sub_le_self _ (by positivity))
  induction n with
  | zero => simp only [radial,range_zero,sum_empty,Nat.cast_zero,add_zero];field_simp;linarith
  | succ n ih =>
    rw [radial_succ,Nat.cast_succ,← add_assoc x]
    linarith only [ih,shell_step hx n]

theorem layer_scalar {y : ℝ} (hs : 0 < s) (ha : 0 < a) (he : 0 < e)
    (hy : 0 < y) (hl : y ≤ a*e) :
    layer s e ≤ a^2 * (2*(a*s)^2/(y^2*(a*s+(y-1)+1)^2)) := by
  have h1 : (a*s+(y-1)+1)^2 ≤ 2*a^2*(s^2+e^2) := by
    rw [show a*s+(y-1)+1 = a*s+y by ring]
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_right hl (a*s)) 2).trans
      (by nlinarith only [sq_nonneg (a*s-a*e)])
  have h2 := mul_le_mul (pow_le_pow_left₀ hy.le hl 2) h1 (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 < a*s+(y-1)+1 := by linarith only [mul_pos ha hs,hy]
  rw [layer,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg s)]

end Mesh

end Kondo
