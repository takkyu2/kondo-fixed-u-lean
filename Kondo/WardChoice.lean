module

public import Kondo.WardOrbit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M D : Type} {C U d : I → I → ℝ} {V J P Q R : I → Poly I M}
  {G : Input I M} {X Y : Poly I M} {q p dt a b : ℝ} {i j : I} {m : List M}
  {A B L : List I} {k u : Key I M}
variable {e f : Warp I M}
variable [Fintype I] [Fintype M]

namespace Warp

theorem average_local (C U : I → I → ℝ) (V : I → Poly I M)
    (hq : 0 < q) (hp : 0 < p) (h : Localized P d q p a) :
    Localized (average C U d V P) d q p a := by
  intro i
  rw [average,Pi.smul_apply,budgetF_scale,abs_of_pos (slot_pos _ _ _ _),Finset.sum_apply]
  refine le_trans ?_ (average_const C U d V a).le
  apply mul_le_mul_of_nonneg_left _ (slot_pos _ _ _ _).le
  refine (budgetF_sum _ _ fun k => (legCost_pos hq hp _ k).le).trans ?_
  exact sum_le_sum fun e _ => e.property.localize h i

theorem average_exact (ho : ∀ i, InSector 1 (V i))
    (hp : ∀ i, Exact C U (joined dt C V) (rest V i) (P i))
    (d : I → I → ℝ) (i : I) :
    Exact C U (joined dt C V) (rest V i) (average C U d V P i) := by
  intro G h
  rw [average,Pi.smul_apply,evalF_scale,Finset.sum_apply,evalF_sum]
  refine Eq.trans ?_ (average_const C U d V _)
  exact congrArg (slot C U d V * ·) (sum_congr rfl fun x _ => x.property.exact ho hp i _ h)

theorem choice {s δ : ℝ} (h : Level V d q δ s) (hg : Gate dt C U d s) :
    ∃ P Q, Solved dt C U d q δ s V P Q ∧ ∀ e : Warp I M, e.Fits C U d V → e.act P = P := by
  obtain ⟨P,h₁,h₂,h₃⟩ := h.reduce hg
  have ha := amp_pos h.scale
  obtain ⟨Q,hQ⟩ := h.solve hg
    (average_local C U V (mul_pos h.account h.scale) (by unfold lowPrice; positivity) h₂)
    (average_odd C U d V h₁) (average_exact h.odd h₃ d)
  exact ⟨_,Q,hQ,fun _ he => he.average P⟩

end Warp

end Reduction

end Kondo
