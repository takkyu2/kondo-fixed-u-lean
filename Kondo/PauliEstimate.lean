module

public import Kondo.PauliMarch

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I M : Type} {a : Dir} {d e : Bool} {x : X} {g u dt s q δ r : ℝ}
  {C U H : I → I → ℝ} {V P Q : I → Poly I M} {A B L : Poly I M} {k : Key I M}
  {F : Warp I M} {l : List (Token X)}

/-- Separate the weight of actual fermion legs from that of pure spin words. -/
structure PairEstimate (q s : ℝ) (a : Dir) (Z : VertexPoly X) : Prop where
  even : InSector 0 Z
  charge : ∀ l, Z (l,[]) ≠ 0 → chargeSum l = axis a
  live : budgetF (livePair Z) (unitCost 4 (highPrice s)) ≤ 2^15*spinScale q s^2
  spent : budgetF (spentPair Z) (unitCost 16 1) ≤ 2^22/q

theorem pair_estimate (hq : 0 < q) (hs : 0 < s) (hu : s < 1) (hc : 16 ≤ q*s)
    (a : Dir) {Z : VertexPoly X} (h : PairBound q s Z) :
    PairEstimate q s a (projectedPair a Z) := by
  have hb := h.project hq hs a
  refine ⟨hb.even,fun _ => projected_charge _ _,?_,?_⟩
  · have hp := amp_pos hs
    refine le_trans (budgetF_mono _ ?_) (hb.live.trans ?_)
    · intro k _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
        ((show (4:ℝ) ≤ 16 by norm_num).trans hc) _) (by unfold highPrice; positivity)
    rw [ite_eq_right hu.ne,mul_assoc]
    exact mul_le_mul_of_nonneg_left (spinScale_square (q:=q) hs) (by positivity)
  rw [spentPair,budgetF_filter]
  refine le_trans (budgetF_mono _ ?_) (hb.spent.trans ?_)
  · rintro ⟨l,Y⟩ hk
    by_cases hy : Y = []
    · subst Y
      have hn : l ≠ [] := by
        intro he
        have hh := projected_charge _ _ (Finsupp.mem_support_iff.mp hk)
        exact axis_ne _ (hh.symm.trans (by simp [he,chargeSum]))
      simp [spentCost,unitCost,hn]
    simp [spentCost,hy]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

end Reduction

end Kondo
