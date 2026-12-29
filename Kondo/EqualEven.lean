module

public import Kondo.EqualLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas

variable {m n r : ℕ} {dt s t q δ g u T b : ℝ} {E : Levels (oneBody (cubeJ m))}
  {U : List (Gas.Field (Cube m))} {y : Lab (Cube m)}

set_option exponentiation.threshold 2048

def pin (g : ℝ) := (1/2^30)/g

theorem pin_pos (hg : 0 < g) : 0 < pin g := by unfold pin; positivity

theorem pin_room (hg : 0 < g) (hl : g ≤ 1/2^250) : 16 ≤ pin g * descend 1 := by
  rw [pin,div_mul_eq_mul_div,le_div_iff₀ hg,descend]
  apply le_trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  norm_num

theorem pin_ratio (hg : 0 < g) (hs : 0 < s) : 2 * ratio (pin g) s = 2^51 * g / s := by
  unfold ratio pin
  field_simp

theorem pin_cost (hg : 0 < g) (hv : |t| ≤ g) : |t| * pin g ≤ 1/2^29 / 2 := by
  apply le_trans (mul_le_mul_of_nonneg_right hv (pin_pos hg).le)
  rw [pin, mul_div_cancel₀ _ hg.ne']
  norm_num

end Chrono

end Reduction

end Kondo
