module

public import Kondo.SiteRGBase
public import Kondo.RateMove

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {X : Type} {g u p q : ℝ} {d : X → X → ℝ}

theorem source_cost {z : Gas.Field X → Gas.Field X → ℝ}
    (hd : ∀ o x t v y, z (o,x,t) (v,x,y) = 0)
    (hp : 0 < p) (hq : 0 < q) (g u : ℝ) :
    Localized (interaction g u) z q p (3*(|g|/4*(q*p)) + |u| *p^3) := by
  rintro ⟨o,x,t⟩
  unfold interaction coupling hubbard
  have h (k : Key (Gas.Field X) (Token X)) :=
    (legCost_pos hq hp (z (o,x,t)) k).le
  refine (budgetF_add _ _ h).trans (add_le_add ((budgetF_sum _ _ h).trans ?_) ?_)
  · simp only [budgetF_single]
    simp [legCost,unitCost,hd,abs_mul,Gas.Dir]
  rw [budgetF_single]
  simp [legCost,unitCost,cubicWord,hd,abs_mul]

theorem hubbard_cost {z : Gas.Field X → Gas.Field X → ℝ}
    (hd : ∀ o x t v y, z (o,x,t) (v,x,y) = 0)
    (p q u : ℝ) (i : Gas.Field X) :
    budgetF (hubbard u i) (legCost q p (z i)) = |u| *p^3 := by
  rcases i with ⟨o,x,t⟩
  rw [hubbard,budgetF_single]
  simp [legCost,unitCost,cubicWord,hd,abs_mul]

end Reduction

end Kondo
