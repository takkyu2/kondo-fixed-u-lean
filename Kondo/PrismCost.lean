module

public import Kondo.PrismMasks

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

def level₁ : ℝ := 1/2^80
def level₂ : ℝ := 1/2^65

set_option exponentiation.threshold 2048

theorem level₁_ok : 0 < level₁ ∧ level₁ ≤ 1 := by norm_num [level₁]
theorem level₂_ok : 0 < level₂ ∧ level₂ ≤ 1 := by norm_num [level₂]

theorem level₁_rank : descend (descend (descend (descend (descend 1)))) =
    level₁ := by norm_num [level₁,descend]

theorem level₁_room (hg : 0 < g) (hl : g ≤ 1/2^250) : 16 ≤ pin g * level₁ := by
  rw [pin,div_mul_eq_mul_div,le_div_iff₀ hg,level₁]
  exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans (by norm_num)

theorem level₁_price (hb : 0 < b) (hg : 0 < g) :
    filteredPrice b (pin g) level₁ ≤ b*g/2^82 := by
  have hs := level₁_ok.1
  unfold filteredPrice terminalPrice
  rw [mul_pow,mul_pow,amp_sq hs,mul_comm 2 b,mul_assoc b 2,pin_ratio hg hs]
  unfold level₁
  norm_num
  linarith only [mul_pos hb hg]

end Chrono

end Reduction

end Kondo
