module

public import Kondo.JettyFour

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

def middleScale : ℝ := 1/2^32

theorem middle_ok : 0 < middleScale ∧ middleScale ≤ 1 := by norm_num [middleScale]

theorem middle_rank : descend (descend 1) = middleScale := by
  norm_num [middleScale,descend]

set_option exponentiation.threshold 2048 in
theorem middle_room (hg : 0 < g) (hl : g ≤ 1/2^250) : 16 ≤ pin g * middleScale := by
  rw [pin,div_mul_eq_mul_div,le_div_iff₀ hg,middleScale]
  exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans (by norm_num)

theorem Data.two_steps (h : Data lab E q δ n) :
    ∃ W L, March (n:=n) E (lab.dt n) lab.T q δ lab.g lab.u middleScale W L := by
  rw [← middle_rank]
  obtain ⟨_,_,h1⟩ := march_first h.detail h.account h.cost h.low h.small h.tiny
  exact h1.down h.detail

end Chrono

end Reduction

end Kondo
