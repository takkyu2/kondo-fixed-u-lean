module

public import Kondo.EstuaryEnergy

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

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

open DOS
variable {η : V → ℝ}

theorem raw_difference (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (x : V) (hS : ∀ i, |S i| ≤ 1) (hs : 0 < s) (hd : s ≤ d) :
    |rawArea J x S s - rawArea J x S d| ≤ ∑ i, (freeTail J s i x - freeTail J d i x) := by
  rw [rawArea,rawArea,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [bubble_tail hj hp hs,bubble_tail hj hp (hs.trans_le hd),← sub_mul,← mul_sub,
    abs_mul,abs_mul,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr (tail_order hj hs hd x i))]
  have hh := sub_nonneg.mpr (tail_order hj hs hd x i)
  refine (mul_le_of_le_one_right (by positivity) (hS i)).trans ?_
  exact mul_le_of_le_one_left hh ((mul_le_of_le_one_right
    (abs_nonneg _) (Gas.unit_abs (hp.1 x))).trans (Gas.unit_abs (hp.1 i)))

theorem InverseRow.raw (h : InverseRow E) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (x : V) (hS : ∀ i, |S i| ≤ 1) (hd : 0 < d) :
    |2*(-Real.pi) * staticSum E x S - rawArea J x S d| ≤ 2*d := by
  refine le_of_tendsto ((h.raw_limit hj x S).sub_const (rawArea J x S d)).abs ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)] with s hs hl
  exact (raw_difference hj hp x hS hs (le_of_lt hl)).trans (h.tail hj x hs (le_of_lt hl))

end Chrono

end Reduction

end Kondo
