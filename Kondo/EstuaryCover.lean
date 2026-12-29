module

public import Kondo.EstuaryTotal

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

theorem InverseRow.square_row (h : InverseRow E) (hj : ∀ i j, J i j = J j i)
    (x : V) (ht : 0 < t) : qSq J x t ≤ 2 := by
  rw [← qRow_eq (to_free E) hj ht]
  refine (le_trans ?_ (h.debt x)).trans (by norm_num)
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (inv_anti₀ (sq_pos_of_ne_zero (h.gap k)) (le_add_of_nonneg_left (sq_nonneg _))) (sq_nonneg _)

theorem q_integral (hj : ∀ i j, J i j = J j i) (x : V) (hd : 0 < d) :
    (∫ t in Set.Ioi d, qSq J x t) = ∑ i, freeTail J d i x :=
  integral_finsetSum _ (fun i _ => tail_integrable hj hd i x)

theorem tail_order (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (hd : s ≤ d) (x i : V) :
    freeTail J d i x ≤ freeTail J s i x :=
  setIntegral_mono_set (tail_integrable hj hs i x) (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ ht => lt_of_le_of_lt hd ht)

end Chrono

end Reduction

end Kondo
