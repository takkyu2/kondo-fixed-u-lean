module

public import Kondo.JettyGram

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

variable {I : Type} [Fintype I] {A B C D F R P : Matrix I I ℝ}
  {x y z w i j : I} {a b t s g u q δ dt : ℝ}
  {G H : List I → ℝ} {U : List (I → ℝ)} {m n : ℕ}

variable {V : Type} [Fintype V] {y₀ : Lab V}
  {L R₀ D₀ A₀ : Pane V n} {E : Levels (oneBody (cubeJ m))} {lab : Lab (Cube m)}

set_option exponentiation.threshold 2048

theorem middle_price (hb : 0 < b) (hg : 0 < g) :
    filteredPrice b (pin g) middleScale ≤ 2^41*b*g := by
  have hs := middle_ok.1
  unfold filteredPrice terminalPrice
  rw [mul_pow,mul_pow,amp_sq hs,mul_comm 2 b,mul_assoc b 2,pin_ratio hg hs]
  unfold middleScale
  norm_num
  linarith only [mul_pos hb hg]

theorem middle_four (hb : 0 < b) (hg : 0 < g) :
    10 * (2*b*ratio (pin g) middleScale) * (terminalPrice middleScale)^4 ≤ b*g := by
  have hs := middle_ok.1
  unfold terminalPrice
  rw [show 4 = 2*2 from rfl,pow_mul,mul_pow,amp_sq hs,mul_comm 2 b,mul_assoc b 2,pin_ratio hg hs]
  unfold middleScale
  norm_num
  linarith only [mul_pos hb hg]

end Chrono

end Reduction

end Kondo
