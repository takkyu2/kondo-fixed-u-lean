module

public import Kondo.PauliPrice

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

theorem even_reflect (d : Bool) (a : Dir) {Z : VertexPoly X} (h : InSector 0 Z) :
    InSector 0 (symPair d a Z) := by
  apply InSector.smul
  apply h.add
  apply InSector.smul
  intro k hk
  obtain ⟨l,rfl⟩ := (pauliWarp X d).key.surjective k
  have hn := right_ne_zero_of_mul ((pauliWarp X d).turn_at Z l ▸ Finsupp.mem_support_iff.mp hk :
    (pauliWarp X d).phase l * Z l ≠ 0)
  simpa only [Warp.key_apply,sector,List.length_map] using h l (Finsupp.mem_support_iff.mpr hn)

theorem PairBound.project (hq : 0 < q) (hs : 0 < s) (a : Dir) {Z : VertexPoly X}
    (h : PairBound q s Z) : PairBound q s (projectedPair a Z) := by
  refine ⟨even_reflect _ _ (even_reflect _ _ h.even),?_,?_⟩
  · have hx := h.live
    rw [livePair,budgetF_filter] at hx ⊢
    refine (projected_cost _ _ ?_ ?_).trans hx
    · intro i
      split
      · exact (unitCost_pos (mul_pos hq hs) (mul_pos (by norm_num) (amp_pos hs)) i).le
      exact le_rfl
    intro d k
    simp [Warp.key_apply,unitCost]
  refine (projected_cost _ _ spent_nn ?_).trans h.spent
  intro d k
  simp [Warp.key_apply,spentCost]

variable [Fintype I] [Fintype M]

theorem Solved.insertion (h : Solved dt C U H q δ s V P Q) (ha : InSector 0 A) :
    ∃ B, InSector 0 B ∧ Exact C U (joined dt C V) A B ∧
      budgetF B (unitCost (q*s) (lowPrice s)) ≤ budgetF A (unitCost (q*s) (highPrice s)) := by
  have hv := h.level
  obtain ⟨B,hb,he,hu⟩ := (h.gate.permit (mul_pos hv.account hv.scale) hv.cost).reduce
    (f:=fun _ => 0) (fun i j => by simpa using hv.hd.nn i j) (InSector.joined hv.odd _ _) ha
  refine ⟨B,hb,he,?_⟩
  have hh (q p : ℝ) : legCost (I:=I) (M:=M) q p (fun _ => 0) = unitCost q p := by
    funext k; simp [legCost,reach_zero]
  simpa only [hh,show 36*amp s+220*amp s = highPrice s
    by unfold highPrice; ring] using hu

end Reduction

end Kondo
