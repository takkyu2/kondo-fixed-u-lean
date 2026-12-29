module

public import Kondo.EqualEven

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

theorem pinned (h : Aligned y E) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hv : |y.g| ≤ g) (hu : |y.u| ≤ 1/2^253) : Setup y E (pin g) (1/2^29) :=
  ⟨h,pin_pos hg,by positivity,by norm_num,pin_cost hg hv,hu.trans (by norm_num),pin_room hg hl⟩

theorem Setup.stocks (h : Setup y E q δ) (hm : gibbs y.core y.T false y.S = 0) :
    ∀ᶠ n in atTop, Safe q 1 (2*y.mass) 512 (y.value (n := 2*n)) := by
  filter_upwards [h.tokens hm] with n hd
  exact hd.initial

def Words {V : Type} [Fintype V] (o : V → ℕ) (A S : Op V) (T g : ℝ) :=
  ∀ W : List (Gas.Field V), W.length % 2 = 0 →
    |gibbs A T false (letters o W * S)| ≤ 2^51 * g * 512^W.length

theorem unit_word {V : Type} [Fintype V] {z : Lab V}
    (hg : 0 < g)
    (hh : ∀ᶠ n in atTop, Safe (pin g) 1 (2*z.mass) 512 (z.value (n := 2*n))) :
    Words z.o z.core z.S z.T g := by
  intro W he
  have hr := z.equal_bound (U := W) (q := pin g) hh he
  rw [pin_ratio hg zero_lt_one,div_one] at hr
  exact hr

end Chrono

end Reduction

end Kondo
