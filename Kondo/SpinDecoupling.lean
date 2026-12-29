module

public import Kondo.MomentCostProduct
public import Kondo.MomentCostZero

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- The localized spins factorize when the exchange vanishes, including
after projection onto exact half filling and at nonzero repulsion. -/
theorem spin_decoupling {V : Type} [Fintype V] (o : V → ℕ) (J : V → V → ℝ)
    (u T s : ℝ) (f : V → ℝ) (c : Bool) :
    let A := H o J 0 u
    partitionQ (A - s • M f) T c = partitionQ A T c * ∏ i, Real.cosh (s/T*f i/2) ∧
    gibbs A T c (∑ i : V, atSite i exchange) = 0 := by
  intro A
  refine ⟨?_,MomentCost.zero_exchange o J u T c⟩
  rw [partitionQ,trace_mul_comm,partitionQ,trace_mul_comm (heat A T)]
  apply MomentCost.insert_product
  intro i
  have hc : Commute (atSite i Gas.px) (totalQ V) := by
    apply Commute.sum_right
    exact fun j _ => MomentCost.count i j
  exact (select_comm hc.symm.eq c).symm

end Kondo
