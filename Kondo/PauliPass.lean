module

public import Kondo.PauliSpent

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

theorem spent_even (h : InSector 0 A) : InSector 0 (spentPair A) := by
  intro k hk
  rw [spentPair,Finsupp.support_filter] at hk
  exact h _ (mem_filter.mp hk).1

theorem spent_live (A : Poly I M) : spentPair A + livePair A = A := by
  ext k
  simp [spentPair,livePair]

theorem live_add (A B : Poly I M) : livePair (spentPair A+B) = livePair B := by
  ext k
  by_cases h : k.2 = [] <;> simp [livePair,spentPair,h]

variable [Fintype I] [Fintype M]

theorem Exact.with_spent (h : Exact C U V (livePair A) B) :
    Exact C U V A (spentPair A+B) := by
  intro G hg
  have he : evalF (spentPair A) (boundary G) = evalF (spentPair A) (sample G) := by
    apply evalF_same
    intro k hk
    rw [spentPair,Finsupp.support_filter] at hk
    rcases k with ⟨m,Y⟩
    have hY : Y = [] := (mem_filter.mp hk).2
    subst Y
    rfl
  rw [evalF_add,h G hg,he,← evalF_add,spent_live]

theorem Solved.pair (h : Solved dt C U H q δ s V P Q)
    (ha : PairBound q s A) (hc : 16 ≤ q*s) :
    ∃ B, PairBound q (descend s) B ∧ Exact C U (joined dt C V) A B := by
  obtain ⟨B,hb,he,hu⟩ := h.insertion (live_even ha.even)
  have hx := h.level
  have hv := hu.trans (ha.loose hx.scale)
  refine ⟨spentPair A+B,⟨(spent_even ha.even).add hb,?_,?_⟩,he.with_spent⟩
  · rw [live_add]
    have ht : descend s < 1 := by unfold descend;linarith only [hx.unit]
    rw [ite_eq_right ht.ne]
    exact pair_shrink hx.account hx.scale hb hv
  refine (budgetF_add _ _ spent_nn).trans ((add_le_add
    ((budgetF_part _ _ spent_nn).trans ha.spent)
    (pair_grow hx.account hx.scale hx.unit hc hv)).trans_eq ?_)
  ring

end Reduction

end Kondo
