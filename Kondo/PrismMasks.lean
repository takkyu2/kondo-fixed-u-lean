module

public import Kondo.PrismScale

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

variable {V : Type} [Fintype V] {l : Pick V n} (z : Lab V)

def filteredPrice (b q s : ℝ) := 2*b * ratio q s * (terminalPrice s ^ 2 + (36*amp s)^2)

theorem Lab.filtered {R D A : Pane V n} (hf : Focus (z.F n) R D A s)
    (hq : 0 < q) (hc : Safe q s (2*z.mass) (terminalPrice s) (z.group R D)) :
    Cells (R*A*z.pairs (n := n) []*(R*A)ᵀ) (filteredPrice z.mass q s) := by
  have hp := z.mass_pos
  have hr := ratio_pos hq hf.small
  refine Cells.both ?_ hf.path (by unfold filteredPrice;positivity)
  intro i j
  have he := z.group_pair hf i j
  have hh := hc.2 [i,j] (by norm_num)
  have hu := hc.2 [] (by norm_num)
  simp only [List.length_cons,List.length_nil,pow_zero,mul_one,Nat.reduceAdd] at hh hu
  have hv := mul_le_mul (Focus.gap_two (F := Matrix.of (z.F n)) hf z.flip i j) hu (abs_nonneg _) (sq_nonneg _)
  rw [← abs_mul] at hv
  rw [← sub_eq_of_eq_add he]
  unfold filteredPrice
  exact (abs_sub _ _).trans ((add_le_add hh hv).trans_eq (by ring))

end Chrono

end Reduction

end Kondo
