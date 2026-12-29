module

public import Kondo.CliffMode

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {T e a b t : ℝ} {n : ℕ} {E : Levels (oneBody J)}

theorem green_diagonal (E : Levels (oneBody J)) (ht : 0 < T) (x : Slot V n) :
    onGrid E T n x x ≤ 0 := by
  unfold onGrid freeGrid
  refine sum_nonpos fun k _ => ?_
  rw [ite_eq_right (lt_irrefl _),← sq,fermi,ite_eq_right ht.ne',mul_neg]
  exact neg_nonpos.mpr (by positivity)

theorem centered_size (E : Levels (oneBody J)) (ht : 0 < T) (hn : 0 < n)
    (x y : Slot V n) : |(onGrid E T n - reverseHalf (Slot V n)) x y| ≤ 1 := by
  have hh := green_size E ht hn x y
  by_cases he : x = y
  · subst y
    simp only [Pi.sub_apply,reverseHalf,ite_true]
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hh).1,green_diagonal E ht x]
  simpa only [Pi.sub_apply,reverseHalf,ite_eq_right he,sub_zero] using hh

theorem kernel_size {X : Type} {f : X → X → ℝ} (hf : ∀ x y, |f x y| ≤ 1)
    (i j : Gas.Field X) : |Gas.kernel f i j| ≤ 1 := by
  simp only [Gas.kernel,Wick.pairing,Gas.diagonalSpin]
  split_ifs <;> simp [hf]

end Chrono

end Reduction

end Kondo
