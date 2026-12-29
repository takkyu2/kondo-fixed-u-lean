module

public import Kondo.PauliProject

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

def livePair (A : Poly I M) := A.filter (fun k => k.2 ≠ [])
def spentPair (A : Poly I M) := A.filter (fun k => k.2 = [])

def spentCost (k : Key I M) :=
  if k.2 = [] ∧ k.1 ≠ [] then (16:ℝ)^k.1.length else 0

theorem spent_nn (k : Key I M) : 0 ≤ spentCost k := by
  unfold spentCost; split <;> positivity

structure PairBound (q s : ℝ) (A : Poly I M) : Prop where
  even : InSector 0 A
  live : budgetF (livePair A) (unitCost (q*s) (highPrice s)) ≤ (if s = 1 then 2^17 else 2^15)*s*amp s
  spent : budgetF A spentCost ≤ 2^22/q*(1-s)

theorem PairBound.loose (h : PairBound q s A) (hs : 0 < s) :
    budgetF (livePair A) (unitCost (q*s) (highPrice s)) ≤ 2^17*s*amp s := by
  have ha := amp_pos hs
  refine h.live.trans ?_
  split
  · exact le_rfl
  gcongr <;> norm_num

theorem pair_start (hq : 0 < q) (x : X) (a : Dir) : PairBound q 1 (pauliPair x a) := by
  refine ⟨pauli_sector x a,?_,?_⟩
  · refine (budgetF_part _ _ (fun k => (unitCost_pos (by positivity : 0 < q*1)
        (by norm_num [highPrice,amp] : 0 < highPrice 1) k).le)).trans ?_
    unfold pauliPair
    refine (budgetF_sum _ _ (fun k => (unitCost_pos (by positivity : 0 < q*1)
        (by norm_num [highPrice,amp] : 0 < highPrice 1) k).le)).trans ?_
    norm_num [budgetF_single,unitCost,highPrice,amp,Fintype.sum_bool]
  unfold pauliPair
  refine (budgetF_sum _ _ spent_nn).trans ?_
  simp [budgetF_single,spentCost]

theorem live_even (h : InSector 0 A) : InSector 0 (livePair A) := by
  intro k hk
  rw [livePair,Finsupp.support_filter] at hk
  exact h _ (mem_filter.mp hk).1

theorem live_length (h : InSector 0 A) (hk : k ∈ (livePair A).support) : 2 ≤ k.2.length := by
  have ht : k.2.length % 2 = 0 := live_even h _ hk
  rw [livePair,Finsupp.support_filter] at hk
  have hn := List.length_pos_iff.mpr (mem_filter.mp hk).2
  omega

end Reduction

end Kondo
