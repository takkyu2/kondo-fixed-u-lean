module

public import Kondo.CubicGreen

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

/-- Weight for the lowest nonconstant frequencies, on a cube of side L. -/
def cut (x : ℝ) (j : ℕ) :=
  if (j:ℝ)+1 ≤ x then 1/((j:ℝ)+1)^2 else 0

theorem cut_nn (x : ℝ) (j : ℕ) : 0 ≤ cut x j := by
  unfold cut
  split <;> positivity

theorem radial_cut {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    radial n (cut x) ≤ 3*n ∧ radial n (cut x) ≤ 3*x := by
  induction n with
  | zero => simpa [radial] using (show 0 ≤ 3*x by positivity)
  | succ n ih =>
    rw [radial_succ,Nat.cast_succ,cut]
    split
    · next hh =>
      have he : (3*(n:ℝ)^2+3*n+1)*(1/((n:ℝ)+1)^2) ≤ 3 := by
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith only [Nat.cast_nonneg (α:=ℝ) n]
      constructor <;> linarith only [ih.1,he,hh]
    · rw [mul_zero,add_zero]
      exact ⟨by linarith only [ih.1],ih.2⟩

theorem split_cost (hd : 0 < d) (k : Cube m) :
    (Cubic.Q k)⁻¹ ≤ d^2 + ((4*m+6:ℕ):ℝ)^2 * cut (((4*m+6:ℕ):ℝ)/d) (radius k) := by
  by_cases hk : k = 0
  · rw [hk,Q_zero,_root_.inv_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (cut_nn _ _))
  have hr : (1:ℝ) ≤ radius k := by exact_mod_cast radius_pos hk
  have he : ((radius k:ℝ)+1)^2 ≤ ((4*m+6:ℕ):ℝ)^2 * Cubic.Q k :=
    (pow_le_pow_left₀ (by positivity) (show (radius k:ℝ)+1 ≤ 4*radius k by linarith) 2).trans
      (gap_arc k)
  have hq := Q_pos hk
  have hx : (Cubic.Q k)⁻¹ ≤ ((4*m+6:ℕ):ℝ)^2/((radius k:ℝ)+1)^2 := by
    rw [inv_eq_one_div,div_le_div_iff₀ hq (by positivity),one_mul]
    exact he
  rw [cut]
  split
  · rw [← mul_div_assoc,mul_one]
    exact hx.trans (le_add_of_nonneg_left (sq_nonneg _))
  · next hh =>
    rw [mul_zero,add_zero]
    refine hx.trans ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by rw [div_le_iff₀ (by positivity),mul_comm d]; exact ((div_lt_iff₀ hd).mp
        (lt_of_not_ge hh)).le) 2

end Bragg

end Kondo
